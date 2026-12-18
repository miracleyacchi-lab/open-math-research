#!/usr/bin/env python3
"""Split a generated single-ticket bundle into six acyclic receiver modules."""
from pathlib import Path
import argparse, hashlib, json, re, shutil
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('bundle',type=Path)
p.add_argument('out',type=Path)
p.add_argument('--no-copy-input',action='store_true')
a=p.parse_args()
m=re.fullmatch(r'PairedCatalogBundle(A(\d+)B(\d+)C(\d+))(R(\d+))(?:Optimized)?\.lean',a.bundle.name)
if not m: p.error('expected PairedCatalogBundleA<a>B<b>C<c>R<g>.lean')
fmt,A,B,C,rec,G=m.groups()
assert 0 <= int(G) < int(A)
src=a.bundle.read_text()
heads=re.findall(r'^import (\S+)$',src,re.M)
cuts=[x.start() for x in re.finditer('^namespace ',src,re.M)]
assert len(cuts)==6,('six emitted namespace blocks required',a.bundle)
chunks=[src[i:j].strip() for i,j in zip(cuts,cuts[1:]+[len(src)])]
rawns=f'RectangularH3.SmallWide.Paired186.Input{fmt}.{rec}'
bankns=f'RectangularH3.SmallWide.Split186.Pilot{A}_{B}_{C}_{rec}'
assert [x.splitlines()[0] for x in chunks]==['namespace '+n for n in (rawns,rawns,bankns,rawns,rawns,rawns)]
assert all(re.search(r'^end '+re.escape(x.splitlines()[0][len('namespace '):])+r'$',x,re.M) for x in chunks)
for x,y in zip(chunks,('def rawLabels','theorem rawChecks','def spec','def middleDecode','theorem tagAgree','_receiver')):
 assert y in x,('unexpected emitter chunk',y)
base=f'PairedCatalogSplit{fmt}{rec}'
labels=['Rows','Raw','Bank','Middle','Tags','Receiver']
names=[base+l for l in labels]
rows,raw,bank,middle,tags,final=names
inputStem='PairedInput'+fmt
common=[inputStem,inputStem+'Bands']
# Preserve the existing rawRows sharing; accept an initially duplicated bare
# bundle only if its two lists match as literal texts, not by heuristic.
rawdef=re.search(r'^def rawLabels \(i : Fin (\d+)\).*?(?=^def thirdLabels)',chunks[0],re.M|re.S)
bankdef=re.search(r'^def rawRow \(i : Fin (\d+)\).*?(?=^def donorMass)',chunks[2],re.M|re.S)
assert rawdef and bankdef and rawdef[1]==bankdef[1]
shared=f'def rawRow (i : Fin {rawdef[1]}) : List (Option ℕ) := {rawns}.rawLabels i'
if bankdef[0].strip()!=shared:
 assert bankdef[0].strip()==rawdef[0].strip().replace('def rawLabels ','def rawRow ',1),'raw equality not justified'
 chunks[2]=chunks[2][:bankdef.start()]+shared+'\n\n'+chunks[2][bankdef.end():]
assert chunks[2].count(f'{rawns}.rawLabels i')==1
promoted=[]
for order,chunk in enumerate(chunks):
 for hit in re.finditer(r'^private (?:theorem|def|abbrev) (\w+)\b',chunk,re.M):
  symbol=hit[1]
  if any(re.search(r'\b'+re.escape(symbol)+r'\b',later) for later in chunks[order+1:]):
   promoted.append((order,symbol))
for order,symbol in promoted:
 chunks[order],n=re.subn(r'^private ((?:theorem|def|abbrev) '+re.escape(symbol)+r')\b',r'\1',chunks[order],count=1,flags=re.M)
 assert n==1
# Topological dependency lists: real raw-origin theorems are not imported by
# the bank. All raw numeric data comes from Rows, never from Bank or Tags.
imports=[
 [common[0],'Mathlib.Tactic.FinCases'],
 [rows,common[1]],
 [rows,'PairedCatalogBankArithmetic189','Mathlib.Tactic.FinCases'],
 [bank,common[1],'PairedCatalogAssemble190','PairedCatalogBankBuild189','SplitR2UnitMiddle171'],
 [middle,raw,'PairedCatalogTagValue190'],
 [tags],
]
if 'PairedCatalogBankBulk189' in heads: imports[2].append('PairedCatalogBankBulk189')
unknown=set(heads)-{m for st in imports for m in st}
assert not unknown,('unexpected unsplit imports',unknown)
for i,deps in enumerate(imports):
 assert not (set(names[i:]) & set(deps)),('cycle',names[i],deps)
def hashbytes(data): return hashlib.sha256(data).hexdigest()
def put(path,data):
 if path.exists():
  assert path.read_bytes()==data,('would overwrite a different file',path)
 else: path.write_bytes(data)
a.out.mkdir(parents=True,exist_ok=True)
if not a.no_copy_input:
 for m in common:
  f=a.bundle.parent/(m+'.lean')
  put(a.out/f.name,f.read_bytes())
for m,deps,body in zip(names,imports,chunks):
 text=''.join('import '+dep+'\n' for dep in deps)+'\n'+body+'\n'
 put(a.out/(m+'.lean'),text.encode())
rel=[x+'.lean' for x in names]
metadata=dict(bundle=a.bundle.name, bundle_sha256=hashbytes(a.bundle.read_bytes()),
 source_inputs=common, stages=[dict(module=m,imports=deps) for m,deps in zip(names,imports)],
 exported_for_successors=[dict(module=names[i],theorem=x) for i,x in promoted],
 sources_sha256={f:hashbytes((a.out/f).read_bytes()) for f in rel})
put(a.out/(base+'.json'),(json.dumps(metadata,indent=2)+'\n').encode())
print(' -> '.join(names))
