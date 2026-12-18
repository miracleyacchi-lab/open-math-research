#!/usr/bin/env python3
"""Render one Lean chunk only once actual GridSpan names are supplied."""
import json, re, sys
from pathlib import Path
chunk_id=int(sys.argv[1])
chunks=json.loads(Path(sys.argv[2]).read_text())
cases=[tuple(q) for q in chunks[chunk_id]]
known={}
for line in Path(sys.argv[3]).read_text().splitlines():
    a,b,c,mod,thm=line.split('\t')
    key=(int(a),int(b),int(c))
    assert key not in known
    assert all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',s) for s in (mod,thm))
    known[key]=(mod,thm)
missing=[p for p in cases if p not in known]
if missing: raise SystemExit(f'missing fixed-format GridSpan names: {missing}')
print('import NearPairedCases192')
for name in dict.fromkeys(known[p][0] for p in cases): print('import '+name)
print('\nnamespace RectangularH3.SmallWide.Caps148\n')
print(f'theorem paired_complete_chunk{chunk_id}_192 : NearChunk192 pairedChunk{chunk_id}192 := by')
print('  change NearChunk192 ['+', '.join(f'({a},{b},{c})' for a,b,c in cases)+']')
for p in cases: print('  apply NearChunk192.cons '+known[p][1])
print('  exact NearChunk192.nil\n')
print(f'#print axioms paired_complete_chunk{chunk_id}_192')
print('end RectangularH3.SmallWide.Caps148')
