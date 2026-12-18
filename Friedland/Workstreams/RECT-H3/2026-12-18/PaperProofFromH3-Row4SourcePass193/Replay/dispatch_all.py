#!/usr/bin/env python3
"""GridSpan dispatch with unresolved geometry localized to five named dual formats."""
import json,sys
from pathlib import Path
catalog,chunks,checked,pending,out=map(Path,sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
cs=[json.loads(x) for x in catalog.read_text().splitlines()]
seq=json.loads(chunks.read_text())
base={}
for l in checked.read_text().splitlines():
 a,b,c,m,t=l.split('\t')
 base[int(a),int(b),int(c)]=(m,t)
base[16,78,139]=('PairedCatalogGridA16B78C139','RectangularH3.SmallWide.Paired186.InputA16B78C139.pilot1678139_grid')
for v in json.loads(pending.read_text()):
 assert v['status']=='draft'
 base[tuple(v['format'][:3])]=(v['module'],v['theorem'])
dual={tuple(x['format'][:3]) for x in cs if x['multi']}
full={tuple(p) for l in seq for p in l}
assert len(dual)==5 and (dual|base.keys())==full and not (dual&base.keys())
ns='RectangularH3.SmallWide.Caps148'
def indent(t): return '  '+t
def fmt(k): return 'd'+'_'.join(map(str,k))
def lit(k): return '('+','.join(map(str,k))+')'
def write(n,s): (out/(n+'.lean')).write_text(s)
def imp(mods): return ''.join('import '+m+'\n' for m in dict.fromkeys(mods))
def scope(s): return f'\nnamespace {ns}\n\n{s}\nend {ns}\n'
write('PairedDualInputs193',imp(['NearPairedCases192'])+scope(
 '/-- Missing two-ticket formats only; every field is a specific original GridSpan goal. -/\n'
 +'structure PairedDualInputs193 : Prop where\n'
 +''.join(f'  {fmt(p)} : NearKey192.goal {lit(p)}\n' for p in sorted(dual))))
files=[]
for i,l in enumerate(seq):
 row=[tuple(x) for x in l]
 name=f'PairedExactChunk{i}193'
 param=' (dual : PairedDualInputs193)' if dual.intersection(row) else ''
 files.append((name,bool(param)))
 proofs=['dual.'+fmt(p) if p in dual else base[p][1] for p in row]
 mods=['NearPairedCases192']+(['PairedDualInputs193'] if param else [])+[base[p][0] for p in row if p in base]
 code=f'theorem pairedExactChunk{i}193{param} : NearChunk192 pairedChunk{i}192 := by\n'
 code+='  refine '+''.join('NearChunk192.cons ?_ (' for _ in row)+'NearChunk192.nil'+')'*len(row)+'\n'
 for p,h in zip(row,proofs):
  code+='  · change NearKey192.goal '+lit(p)+'\n    exact '+h+'\n'
 code+=f'\n#print axioms pairedExactChunk{i}193\n'
 write(name,imp(mods)+scope(code))
code='theorem pairedProofs193 (dual : PairedDualInputs193) : PairedProofs192 where\n'
code+=''.join(f'  chunk{i} := pairedExactChunk{i}193'+(' dual' if x[1] else '')+'\n' for i,x in enumerate(files))
code+='\n#print axioms pairedProofs193\n'
write('PairedExactCatalog193',imp([x[0] for x in files])+scope(code))
