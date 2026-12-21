#!/usr/bin/env python3
from pathlib import Path
from json import loads
p=Path(__file__).resolve().parent
q=loads((p/'certificate.json').read_text())
def arr(x):
    if isinstance(x,list): return '#['+','.join(map(arr,x))+']'
    return str(x)
def field(f):
    return arr([x[f] for x in q['colours']])
template=(p/'Chart.template').read_text()
for k,v in dict(COLOURS=arr(q['colourOfLabels']),COEFFS=arr(q['ownerCoeffs']),
    SCALE=str(q['scale']),REPS=arr([q['colourOfLabels'].index(i) for i in range(8)]),
    WIDTHS=arr([len(x['outside']) for x in q['colours']]),
    SIZES=arr([len(x['slots']) for x in q['colours']]),SLOTS=field('slots'),OUTSIDE=field('outside'),
    ROWS=field('selectedRows')).items():
    template=template.replace('@'+k+'@',v)
assert '@' not in template
(p/'Case3aD7Chart1031.lean').write_text(template)
