#!/usr/bin/env python3
"""Run upstream MathEconLib checks at one clean, immutable checkout."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', required=True, type=Path)
    p.add_argument('--sha', required=True, help='Full expected Git commit SHA')
    p.add_argument('--out', required=True, type=Path, help='New evidence directory outside checkout')
    p.add_argument('--cache-get', action='store_true', help='Fetch pinned Mathlib cache before checks')
    a = p.parse_args()
    repo, out = a.repo.resolve(), a.out.resolve()
    if not re.fullmatch(r'[0-9a-f]{40}', a.sha):
        p.error('--sha must be a full 40-character lowercase SHA')
    if out == repo or repo in out.parents:
        p.error('--out must be outside the checkout')

    def git(*args):
        return subprocess.check_output(['git', *args], cwd=repo, text=True).strip()

    if Path(git('rev-parse', '--show-toplevel')).resolve() != repo:
        p.error('--repo must be the repository root')
    if git('rev-parse', 'HEAD') != a.sha or git('status', '--porcelain', '--untracked-files=all'):
        p.error('Checkout must be clean and at the expected commit')
    required = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                'scripts/update-imports.sh', 'scripts/check-proof-integrity.py']
    if not all((repo / path).is_file() for path in required):
        p.error('Required upstream files missing; inspect current CONTRIBUTING.md')
    out.mkdir(parents=True, exist_ok=False)
    report = {'commit': a.sha, 'toolchain': (repo / 'lean-toolchain').read_text().strip(),
              'inputs_sha256': {path: hashlib.sha256((repo / path).read_bytes()).hexdigest()
                                for path in required}, 'steps': [], 'status': 'incomplete'}

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(name, cmd):
        start = time.monotonic()
        log = out / (name + '.log')
        with log.open('w') as stream:
            try:
                rc = subprocess.run(cmd, cwd=repo, stdout=stream, stderr=subprocess.STDOUT).returncode
            except OSError as exc:
                stream.write(str(exc) + '\n')
                rc = 127
        report['steps'].append({'name': name, 'command': cmd, 'exit': rc,
                                'seconds': round(time.monotonic() - start, 3), 'log': log.name})
        save()
        return rc == 0

    steps = [('lean-version', ['lake', 'env', 'lean', '--version'])]
    if a.cache_get:
        steps.append(('cache-get', ['lake', 'exe', 'cache', 'get']))
    steps += [('imports', ['bash', 'scripts/update-imports.sh', '--check']),
              ('build', ['lake', 'build']),
              ('proof-integrity', ['python3', 'scripts/check-proof-integrity.py'])]
    save()
    try:
        for name, cmd in steps:
            if not run(name, cmd):
                report['status'] = 'failed'
                return 1
        # Do not accept a check whose inputs changed during execution.
        if git('rev-parse', 'HEAD') != a.sha or git('status', '--porcelain', '--untracked-files=all'):
            report['status'] = 'checkout_changed'
            return 1
        audit = repo / '.lake/proof-integrity/report.json'
        if not audit.is_file():
            report['status'] = 'missing_proof_integrity_report'
            return 1
        (out / 'proof-integrity.json').write_bytes(audit.read_bytes())
        report['status'] = 'passed'
        return 0
    finally:
        save()
        print(out / 'report.json')


if __name__ == '__main__':
    sys.exit(main())
