#!/usr/bin/env python3
"""Build and check the modules in src/ on top of the upstream ZF framework.

Usage:
    python3 build.py UPSTREAM_LEAN_DIR [--out DIR] [--lean PATH] [--check]

UPSTREAM_LEAN_DIR is the directory `berkeley/lean` of
https://github.com/hzyhhzy/large-cardinal-research at commit
dbd38d1d69f10c240b806e2f6db9d87e9e9def2d.  Its `.lean` files are copied, unchanged, next to
the files of `src/` into DIR (default `_build`), and every module needed by `MSanity` is
compiled in dependency order with `lean -o`.  Needs Lean 4.33.1 (no Mathlib, no Lake).

--lean PATH   the `lean` executable (default: `lean` on PATH)
--check       afterwards replay everything with `leanchecker --fresh MMain`
              (`leanchecker` is looked up next to `lean`)
"""
import argparse, os, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS = ['MMain', 'MSanity']


def local_imports(build, mod):
    src = (build / f'{mod}.lean').read_text(encoding='utf-8')
    return [m for m in re.findall(r'^import ([\w.]+)', src, re.M) if (build / f'{m}.lean').exists()]


def build_order(build, targets):
    done, seen = [], set()

    def visit(mod, stack=()):
        if mod in seen:
            return
        if mod in stack:
            sys.exit(f'import cycle at {mod}')
        for dep in local_imports(build, mod):
            visit(dep, stack + (mod,))
        seen.add(mod)
        done.append(mod)

    for t in targets:
        visit(t)
    return done


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('upstream', type=Path)
    ap.add_argument('--out', type=Path, default=HERE / '_build')
    ap.add_argument('--lean', default=shutil.which('lean') or 'lean')
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()

    ours = sorted((HERE / 'src').glob('*.lean'))
    theirs = sorted(args.upstream.glob('*.lean'))
    if not theirs:
        sys.exit(f'no .lean files in {args.upstream}')
    clash = {p.name for p in ours} & {p.name for p in theirs}
    if clash:
        sys.exit(f'module name clash with upstream: {sorted(clash)}')

    build = args.out.resolve()
    build.mkdir(parents=True, exist_ok=True)
    for p in theirs + ours:
        dst = build / p.name
        if not dst.exists() or dst.read_bytes() != p.read_bytes():
            shutil.copyfile(p, dst)

    env = dict(os.environ, LEAN_PATH=str(build))
    rebuilt = set()
    for mod in build_order(build, TARGETS):
        src, olean = build / f'{mod}.lean', build / f'{mod}.olean'
        deps = local_imports(build, mod)
        fresh = (olean.exists() and olean.stat().st_mtime >= src.stat().st_mtime
                 and not any(d in rebuilt for d in deps))
        if fresh:
            continue
        t0 = time.time()
        run = subprocess.run([args.lean, '-o', f'{mod}.olean', f'{mod}.lean'], cwd=build, env=env,
                             encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f'[{mod}] exit code {run.returncode}, {time.time() - t0:.0f}s', flush=True)
        if run.stdout.strip():
            print(run.stdout.rstrip(), flush=True)
        if run.returncode:
            if olean.exists():
                olean.unlink()
            sys.exit('BUILD FAILED')
        rebuilt.add(mod)
    print('BUILD OK', flush=True)

    if args.check:
        checker = shutil.which('leanchecker', path=str(Path(args.lean).resolve().parent)) \
            or shutil.which('leanchecker')
        if not checker:
            sys.exit('leanchecker not found')
        path = str(Path(args.lean).resolve().parent) + os.pathsep + os.environ.get('PATH', '')
        run = subprocess.run([checker, '--fresh', 'MMain'], cwd=build, env=dict(env, PATH=path))
        print(f'leanchecker --fresh MMain: exit code {run.returncode}')
        sys.exit(run.returncode)


if __name__ == '__main__':
    main()
