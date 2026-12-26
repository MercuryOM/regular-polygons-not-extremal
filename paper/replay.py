"""Run the certificate checks offline. Use Python 3.10 or later."""
from pathlib import Path
from fractions import Fraction
import hashlib
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))


def integrity():
    seen = set()
    for line in (ROOT / 'SHA256SUMS').read_text('ascii').splitlines():
        digest, name = line.split('  ')
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or path in seen:
            raise ValueError(name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('digest mismatch for ' + name)
        seen.add(path)
    print('PASS SHA-256 for', len(seen), 'listed files')


def core():
    import lower_check as lower
    import continuous as circle

    trace = (ROOT / 'trace.txt').read_text('ascii').splitlines()
    counts = lower.verify(trace, lower.R)
    circle.need(counts == dict(D=42437, S=456, X=457, depth=128))
    print('PASS lower bound', lower.R, '/ 10^24', counts, flush=True)
    data = circle.load('cut1')
    circle.need(data['ppm'] == 1445200 and data['radius'] == 0 and len(data['fans']) == 14)
    circle.verify(data)
    # The geometric transfer is proved in proof.md. Check its rational comparisons.
    pi_upper = Fraction(circle.P + 1, circle.K)
    circle.need(14 * pi_upper < 45 * Fraction(98, 100))
    circle.need(Fraction(data['ppm'], circle.U) + Fraction(45, 360000)
                < Fraction(lower.R, 10**24))
    print('PASS core certificate checks', flush=True)


def extensions():
    import continuous as circle

    for name, ppm, radius in [('circle', 1445060, 0), ('tail', 1445100, 7000)]:
        data = circle.load(name)
        circle.need(data['ppm'] == ppm and data['radius'] == radius and len(data['fans']) == 22)
        circle.verify(data)
    circle.need(714285 * 14000 < circle.M <= 714286 * 14000)
    print('PASS 22 marks and tail', flush=True)


def finite():
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ required for the finite range')
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        old = Path.cwd()
        try:
            os.chdir(tmp)
            runpy.run_path(str(ROOT / 'finite_input.py'), run_name='__main__')
            sys.stdout.flush()
            env = dict(os.environ, TMP=tmp, TEMP=tmp, TMPDIR=tmp)
            env.setdefault('OMP_NUM_THREADS', '4')
            binary = Path(tmp) / ('finite.exe' if os.name == 'nt' else 'finite')
            subprocess.run([compiler, '-std=c++17', '-O3', '-fopenmp',
                            str(ROOT / 'finite.cpp'), '-o', str(binary)], env=env, check=True)
            subprocess.run([str(binary)], env=env, check=True)
        finally:
            os.chdir(old)


if __name__ == '__main__':
    args = sys.argv[1:]
    if not args:
        core()
    elif args == ['--check']:
        integrity()
    elif args == ['--extended']:
        extensions()
    elif args == ['--full']:
        core()
        extensions()
        finite()
        print('PASS all certificate checks')
    else:
        raise SystemExit('usage: python -I -B -S replay.py [--check | --extended | --full]')
