#!/usr/bin/env python3
"""Read-only guard for classified Friedland packages. No Git or network writes."""
import argparse
import datetime
import json
import re
from pathlib import Path


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def check(root):
    errors = []
    registry = load(root / 'targets.json')
    keys = registry['targets']
    routes = registry['routes']
    packages = 0
    for key, route in routes.items():
        for target in route['allowed_targets']:
            if target not in keys:
                errors.append(f'unknown target key {target} in route {key}')
    for workstream in sorted(root.iterdir()):
        if not workstream.is_dir():
            continue
        key = workstream.name
        if key not in routes:
            errors.append(f'unknown workstream directory: {key}')
            continue
        for date in sorted(workstream.iterdir()):
            if not date.is_dir():
                continue
            try:
                if datetime.date.fromisoformat(date.name).isoformat() != date.name:
                    raise ValueError(date.name)
            except ValueError:
                errors.append(f'noncanonical dated directory: {date}')
                continue
            for package in sorted(date.iterdir()):
                if not package.is_dir():
                    errors.append(f'file outside package: {package}')
                    continue
                packages += 1
                if not re.fullmatch(r'[a-z0-9][a-z0-9-]*', package.name):
                    errors.append(f'noncanonical package slug: {package}')
                try:
                    m = load(package / 'TARGETS.json')
                    targets = m['target_ids']
                    allowed = [keys[k]['id'] for k in routes[key]['allowed_targets']]
                    if m['workstream'] != key or not targets or len(set(targets)) != len(targets) or any(t not in allowed for t in targets):
                        errors.append(f'target/path mismatch: {package}')
                    if any(not m.get(k) for k in ('result_type','mathematical_status','lean_status','official_status')):
                        errors.append(f'missing separate result/verification status: {package}')
                    if not (package / 'PROOF.md').is_file():
                        errors.append(f'missing PROOF.md: {package}')
                except (OSError, ValueError, KeyError, TypeError) as exc:
                    errors.append(f'invalid or missing metadata: {package}: {exc}')
    return packages, errors


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, default=Path('Friedland/Workstreams'))
    args = p.parse_args()
    try:
        count, errors = check(args.root)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print('WORKSTREAM_GUARD_FAILED:', exc)
        return 1
    print(f'CLASSIFIED_PACKAGES={count}')
    for error in errors:
        print('STOP:', error)
    print('WORKSTREAM_GUARD_' + ('FAILED' if errors else 'PASSED'))
    return int(bool(errors))


if __name__ == '__main__':
    raise SystemExit(main())
