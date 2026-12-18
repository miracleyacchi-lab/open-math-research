#!/usr/bin/env python3
"""Connect the five dual route receivers to the combined catalog."""
import json,sys
from pathlib import Path
d,out=map(Path,sys.argv[1:])
sc=[json.loads(p.read_text()) for p in sorted(d.glob('*/SCOPE.json'))]
assert len(sc)==5 and sum(len(x['exceptional']) for x in sc)==20
lines=['import PairedExactCatalog193']
fields=[];vals=[]
for q in sc:
 a,b,c,_=q['format']
 f=f'A{a}B{b}C{c}'
 ns=f'RectangularH3.SmallWide.Paired186.Input{f}'
 n=f'd{a}_{b}_{c}'
 lines.append('import PairedCatalogGrid'+f+'FromExceptional')
 fields.append(f'  {n} : {ns}.ExceptionalReceivers')
 vals.append(f'  {n} := {ns}.pilot{a}{b}{c}_grid_of_exceptional p.{n}')
s='\n'.join(lines)+'''

namespace RectangularH3.SmallWide.Caps148

/-- Five disjoint lists of exact receiver obligations; twenty indices in total. -/
structure PairedExceptional193 : Prop where
'''+ '\n'.join(fields)+'''

theorem PairedExceptional193.gridInputs (p : PairedExceptional193) : PairedDualInputs193 where
'''+ '\n'.join(vals)+'''

theorem PairedExceptional193.catalog (p : PairedExceptional193) : PairedProofs192 :=
  pairedProofs193 p.gridInputs

#print axioms PairedExceptional193.catalog
end RectangularH3.SmallWide.Caps148
'''
(out/'PairedConcreteDispatch193.lean').write_text(s)
