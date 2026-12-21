#!/usr/bin/env python3
"""Summarize measured phases from the sealed immutable receipt index."""
import csv
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
import tarfile

R = Path(sys.argv[1])
count = defaultdict(int)
items = []
def metrics(s):
    return re.findall(r'wall=([0-9.]+) peakKiB=(\d+) exit=(\d+)', s)
with (R/'CHECKPOINTS.tsv').open() as f:
    for row in csv.DictReader(f, delimiter='\t'):
        rel = row['archive']
        with tarfile.open(R/rel, 'r:gz') as t:
            def read(n):
                return t.extractfile(n).read()
            a = json.loads(read('BATCH.json'))
            for m in a['modules']:
                names = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",
                                   read(m['strict']).decode(errors='replace'), re.M)
                s = metrics(read(m['strict']).decode(errors='replace'))
                k = metrics(read(m['kernel']).decode(errors='replace'))
                claim = Path(m['source']).stem
                audit = (s[1] if len(s) >= 2 else ('','',''))
                strict = s[0] if s else ('','','')
                kernel = k[-1] if k else ('','','')
                items.append([rel,claim,a['sha256'][m['source']],a['sha256'][m['object']],
                              *strict,*audit,*kernel,
                              ','.join(dict.fromkeys(names))])
                count[rel.split('/')[0]] += 1
with (R/'METRICS.tsv').open('w') as g:
    writer = csv.writer(g, delimiter='\t', lineterminator='\n')
    writer.writerow(['archive','module','source_sha256','olean_sha256',
      *[f'{lab}_{field}' for lab in ('strict','named_audit','kernel') for field in ('seconds','peak_kib','exit')],
      'named_audit_targets'])
    writer.writerows(items)
print(dict(count))
for i, lab in enumerate(('pure strict','separate audit record','pure independent kernel')):
    measured = [float(r[4+3*i]) for r in items if r[4+3*i] and r[6+3*i] == '0']
    print(lab,len(measured),round(sum(measured),3),'seconds (summed successes, not turn elapsed)')
