#!/usr/bin/env python3
"""Combine historical frontier pins with pinned base selected objects.
Equivalent compiled outputs do not override originals by name.
"""
import csv, json, re, sys
from pathlib import Path
old=Path(sys.argv[1]); history=Path(sys.argv[2]); out=Path(sys.argv[3])
pins=json.loads(old.read_text())
for f,key in [(history,'old_expected_olean_sha256'),*((Path(x),'olean_sha256') for x in sys.argv[4:])]:
    with f.open() as s:
        for row in csv.DictReader(s,delimiter='\t'):
            n,h=row['module'],row[key]
            if not re.fullmatch(r'[0-9a-f]{64}',h): raise ValueError((n,h))
            if n in pins and pins[n]!=h: raise ValueError((n,pins[n],h))
            pins[n]=h
out.write_text(json.dumps(pins,sort_keys=True,indent=2)+'\n')
print(f'{len(pins)} unique exact object pins')
