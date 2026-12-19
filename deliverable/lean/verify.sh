#!/usr/bin/env bash
# Run after obtaining the pinned dependencies, e.g. lake env bash verify.sh --replay
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    ""|--replay) ;;
    *) echo "Usage: bash verify.sh [--replay]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'Too many arguments' >&2; exit 2; fi
expected=$(sed 's/^.*:v//' lean-toolchain)
case "$(lean --version)" in
    "Lean (version $expected,"*) ;;
    *) echo "Expected Lean $expected. Check lean-toolchain and PATH." >&2; exit 1 ;;
esac
lean --version
snapshot=$(python3 audit.py --fingerprint)
printf 'Verification input SHA256 %s\n' "$snapshot"
modules=$(python3 audit.py --modules)
read -r -a roots <<<"$modules"
# Always compile the entire project into a newly created directory. Existing
# package oleans are only used for dependencies. Keep results on request.
if [[ -n "${DEPIR_BUILD_DIR:-}" ]]; then
    mkdir -p "$DEPIR_BUILD_DIR"
    out=$(mktemp -d "$DEPIR_BUILD_DIR/depir-XXXXXXXX")
else
    out=$(mktemp -d "${TMPDIR:-/tmp}/depir-XXXXXXXX")
    trap 'rm -rf -- "$out"' EXIT
fi
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for mod in "${roots[@]}"; do
    printf 'checking %s\n' "$mod"
    lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
done
python3 audit.py --check
printf 'All %s modules compiled with -DwarningAsError=true.\n' "${#roots[@]}"
if [[ "${1:-}" = --replay ]]; then
    # Without explicit module names leanchecker searches the whole path.
    # Limit parallelism for machines with modest working memory.
    export LEAN_NUM_THREADS="${DEPIR_REPLAY_THREADS:-2}"
    leanchecker -v "${roots[@]}" 2>&1 | tee "$out/replay.log"
    python3 audit.py --replay-log "$out/replay.log"
fi
if [[ "$(python3 audit.py --fingerprint)" != "$snapshot" ]]; then
    echo 'Sources or check inputs changed during verification.' >&2
    exit 1
fi
printf 'Verification inputs unchanged.\n'

