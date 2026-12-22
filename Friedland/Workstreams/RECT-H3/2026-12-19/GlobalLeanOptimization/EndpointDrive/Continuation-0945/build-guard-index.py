#!/usr/bin/env python3
"""Summarize observed guard intervals against sealed object hashes; not elapsed totals."""
import csv
from decimal import Decimal
from pathlib import Path
import sys

target = Path(__file__).resolve().parent
sealed = {r['module']: r['object_sha256'] for r in
          csv.DictReader((target/'METRICS.tsv').open(), delimiter='\t')}
rows = {}
for root in map(Path, sys.argv[1:]):
    for p in root.rglob('*.guard.tsv'):
        m = p.name.removesuffix('.guard.tsv')
        receipt = p.with_name(m+'.accepted')
        if m not in sealed or not receipt.is_file():
            continue
        if receipt.read_text().splitlines()[1].split()[0] != sealed[m]:
            continue
        s = dict(l.split('\t', 1) for l in p.read_text().splitlines())
        if not {'queued', 'entered', 'left'} <= s.keys():
            continue
        q, e, l = (Decimal(s[k]) for k in ('queued', 'entered', 'left'))
        assert q <= e <= l, p
        v = (str(round(e-q, 3)), str(round(l-e, 3)))
        if m in rows and rows[m] != v:
            raise ValueError(f'Distinct guard logs for {m}')
        rows[m] = v
w = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
w.writerow(('module','object_sha256','shared_lock_wait_s','shared_lock_held_s'))
for m in sorted(sealed):
    w.writerow((m,sealed[m],*rows.get(m, ('',''))))
