#!/usr/bin/env python3
"""Plan exact research import closure; does not run Lean or establish acceptance.

The header inventory is from Lean.readModuleData, not elaboration.
Only pass candidate paths from the recovery ledger, never an unrestricted
filesystem scan. The ordered dependency paths are the fixed packages;
contents of their Mathlib/Lean graphs are pinned separately.
"""
from argparse import ArgumentParser
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import sys

def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

p = ArgumentParser(description=__doc__)
p.add_argument('--headers', type=Path, action='append', required=True)
p.add_argument('--stdlib-path', type=Path, required=True)
p.add_argument('--pins', type=Path, help='JSON map: module → exact SHA-256')
p.add_argument('--inventory', type=Path, required=True)
p.add_argument('--frontier', type=Path, required=True)
p.add_argument('--link-closed', type=Path,
               help='Link selected research observably closed candidates to a NEW directory')
p.add_argument('roots', nargs='+')
a = p.parse_args()
std = [Path(x) for x in a.stdlib_path.read_text().strip().split(':') if x]
absent_std = [str(q) for q in std if not q.is_dir()]
if absent_std:
    print('Not present in fixed package list: '+':'.join(absent_std),file=sys.stderr)
if not any(q.is_dir() for q in std):
    p.error('fixed package paths missing')
pins = json.loads(a.pins.read_text()) if a.pins else {}
candidates = defaultdict(dict)
for f in a.headers:
    for l in f.read_text().splitlines():
        x, kind, deps = l.split('\t', 2)
        q = Path(x).resolve()
        if kind in ('true', 'false') and q.is_file():
            candidates[q.stem][q] = sorted(set(filter(None, deps.split(','))))

known = {}
missing = defaultdict(set)
why = {}
queue = deque((n, 'ROOT') for n in a.roots)
local = []
while queue:
    name, parent = queue.popleft()
    if name in known:
        continue
    if name in why:
        missing[name].add(parent)
        continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    cp = [(q, im) for q, im in candidates[rel.stem].items()
          if q.parts[-len(rel.parts):] == rel.parts]
    sp = [s/rel for s in std if (s/rel).is_file()]
    if sp and cp:
        # Preserve package precedence only with exact matching candidate bytes.
        hs = set(digest(q) for q, _ in cp) | {digest(sp[0])}
        if len(hs) != 1:
            why[name] = 'research/package collision'
    if sp and not name in why:
        known[name] = ('package-boundary', digest(sp[0]), '')
        if name in pins and known[name][1] != pins[name]:
            p.error('package pin mismatch: '+name)
        continue
    ks = defaultdict(list)
    for q, im in cp:
        ks[digest(q)].append((q, im))
    h = pins.get(name)
    if name not in why and not ks:
        why[name] = 'candidate absent'
    elif name not in why and h and h not in ks:
        why[name] = 'expected pin absent'
    elif name not in why and not h and len(ks) != 1:
        why[name] = 'multiple different objects: '+','.join(sorted(ks))
    if name in why:
        missing[name].add(parent)
        continue
    h = h or next(iter(ks))
    path, deps = sorted(ks[h])[0]
    known[name] = ('research', h, ','.join(deps))
    local.append((name, path, rel, h))
    queue.extend((d, name) for d in deps)
with a.inventory.open('w') as f:
    f.write('module\tkind\tolean_sha256\timmediate_imports\n')
    for name, row in sorted(known.items()):
        f.write('\t'.join([name,*row])+'\n')
with a.frontier.open('w') as f:
    f.write('module\timported_by\tstatus\n')
    for n, parents in sorted(missing.items()):
        f.write(f'{n}\t{",".join(sorted(parents))}\t{why[n]}\n')
print(f'{len(local)} selected research, {len(known)-len(local)} package-boundary, {len(missing)} missing/ambiguous')
if a.link_closed:
    if missing:
        sys.exit('will not materialize an incomplete closure')
    a.link_closed.mkdir(parents=False, exist_ok=False)
    for name, path, rel, h in local:
        assert digest(path) == h, name
        dst = a.link_closed/rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.symlink_to(path)
    print('Materialized research selection. Strict/independent verification is separate.')
