#!/usr/bin/env python3
import csv
from decimal import Decimal
import pathlib
import re

p = pathlib.Path(__file__).resolve().parent
fields = ['module','strict_sec','strict_peak_kib','axiom_audit_sec','audit_peak_kib','kernel_sec','kernel_peak_kib','lock_wait_sec','lock_hold_sec']
w = csv.writer(__import__('sys').stdout, delimiter='\t', lineterminator='\n')
w.writerow(fields)
for rec in sorted(p.glob('*.accepted')):
    m = rec.stem
    times = []
    for f in [p/(m+'.strict.log'),p/(m+'.kernel.log')]:
        times.extend(x for pair in re.findall(r'wall=([0-9.]+) peakKiB=(\d+) exit=0',f.read_text()) for x in pair)
    assert len(times)==6,(m,times)
    g=dict((k,Decimal(x)) for k,x in (z.split('\t') for z in (p/(m+'.guard.tsv')).read_text().splitlines()))
    w.writerow([m,*times,round(g['entered']-g['queued'],3),round(g['left']-g['entered'],3)])
