#!/usr/bin/env python3
"""Run the finite arithmetic and protocol checks. Use --full for the
C++17 verifiers including the large rank example and full point matrices.
Lean verification is separate, see README.md.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

HERE = Path(__file__).resolve().parent


def python(name,*args):
    print(f'\n== {name} ==',flush=True)
    run([sys.executable,'-B',name,*args],cwd=HERE,check=True)


def compile_cpp(name,output):
    print(f'\n== {name} ==',flush=True)
    run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall',
         '-Wextra','-Wpedantic',name,'-o',str(output)],cwd=HERE,check=True)


def main():
    if sys.version_info < (3,10) or not __debug__:
        raise SystemExit('Use Python 3.10+ with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also compile and run C++17 checks')
    args = parser.parse_args()
    for test in ['test_depir.py','test_encoding.py','test_stages.py','test_flag.py',
                 'test_product.py','test_compression.py','test_minors.py','check_constant.py',
                 'check_integral.py',
                 'check_bounds.py','check_binary.py','check_lifts.py',
                 'check_curves.py','check_additive.py','check_tradeoff.py']:
        python(test)
    if args.full:
        with TemporaryDirectory(prefix='depir-') as tmp:
            rank = Path(tmp).resolve()/'rank_blocks'
            compile_cpp('rank_blocks.cpp',rank)
            python('check_projective.py','--compiled',str(rank))
            expanded = Path(tmp).resolve()/'rank_expanded'
            compile_cpp('rank_expanded.cpp',expanded)
            python('check_minors.py','--compiled',str(expanded))
            matrix = Path(tmp).resolve()/'verify_matrix'
            compile_cpp('verify_matrix.cpp',matrix)
            run([str(matrix)],check=True,cwd=HERE)
    else:
        python('check_projective.py')
        python('check_minors.py')
    print('\nAll requested checks passed.',flush=True)


if __name__ == '__main__':
    main()
