#!/usr/bin/env python3
"""Regenerate all single-ticket receiver and grid proof terms at the pinned catalog.
Drafts only; a downstream Lean run must check each source before promotion.
"""
import argparse,concurrent.futures,hashlib,json,re,shutil,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('repo',type=Path)
p.add_argument('out',type=Path)
p.add_argument('--coverage',type=Path,default=Path('PinnedCoverage'))
p.add_argument('--bank',type=Path,default=Path('PinnedBank'))
p.add_argument('--prepare',type=Path,default=Path(__file__).with_name('prepare.py'))
p.add_argument('--workers',type=int,default=2)
p.add_argument('--split',type=Path,help='Optional program emitting split shared-source variants in place')
q=p.parse_args()
q.out.mkdir(parents=True,exist_ok=True)
checked={(15,66,118),(16,71,131),(17,76,147),(16,78,139)}
cases=[json.loads(s) for s in (q.coverage/'catalog.jsonl').read_text().splitlines()]
assert len(cases)==102 and len({tuple(c['format'][:3]) for c in cases})==102
def child(args,outpath):
 with outpath.open('w') as f:
  r=subprocess.run([sys.executable,*map(str,args)],stdout=f,stderr=subprocess.PIPE,text=True)
 if r.returncode:
  raise RuntimeError(r.stderr[-3000:])
def filestats(d):
 return [(p.name,hashlib.sha256(p.read_bytes()).hexdigest()) for p in sorted(d.glob('*.lean'))]
def emit(case):
 a,b,c,r=case['format']
 fac=f'A{a}B{b}C{c}'
 d=q.out/fac; d.mkdir(exist_ok=True)
 try:
  with tempfile.TemporaryDirectory(dir=q.out) as tmp:
   w=Path(tmp)
   child([q.coverage/'emit_catalog.py',q.repo,a,b,c],w/'all.json')
   data=json.loads((w/'all.json').read_text())
   assert tuple(data[k] for k in ('a','b','c','rank'))==(a,b,c,r)
   child([q.prepare,w/'all.json',w,'--coverage-dir',q.coverage,'--bank-dir',q.bank],d/'selection.json')
   new=[f'PairedInput{fac}.lean',f'PairedInput{fac}Bands.lean']
   deps=[f'PairedCatalogBundle{fac}R{i}' for i in range(a)]
   n=f'pilot{a}{b}{c}'
   for i,mod in enumerate(deps):
    src=(w/(mod+'.lean')).read_text()
    assert re.search(fr'^theorem {n}_receiver{i}\b',src,re.M)
    assert not re.search(r'(?m)^\s*(?:sorry|admit|axiom)\b',src)
    new.append(mod+'.lean')
   for f in new: (d/f).write_bytes((w/f).read_bytes())
   if q.split and max(len(x['columns']) for x in data['receivers'])>=70:
    subprocess.run([sys.executable,str(q.split),str(w),str(d),str(a),str(b),str(c)],check=True)
   ns=f'RectangularH3.SmallWide.Paired186.Input{fac}'
   grid=''.join(f'import {m}\n' for m in deps)+f'''
namespace {ns}
open RectangularH3.EarlyTransport46 RectangularH3.SmallWide.Paired186
theorem {n}_grid : GridSpan {a} {b} {c} (expected {a} {b} {c}) := by
  change GridSpan {a} {b} {c} {r}
  refine catalog_grid_of_receivers (R:=roster) (next:=next)
    (W:=coreWidth) (T:=tailWidth) (P:=ink) ?_
  intro g
  fin_cases g
'''+''.join(f'  · exact R{i}.{n}_receiver{i}\n' for i in range(a))+f'''
#print axioms {n}_grid
end {ns}
'''
   (d/f'PairedCatalogGrid{fac}.lean').write_text(grid)
   hs=filestats(d)
   (d/'SHA256SUMS').write_text(''.join(f'{hash_}  {name}\n' for name,hash_ in hs))
   return dict(format=[a,b,c,r],status='draft',fileCount=len(hs),module=f'PairedCatalogGrid{fac}',
    theorem=f'{ns}.{n}_grid',receipt_sha256=hashlib.sha256((w/'all.json').read_bytes()).hexdigest(),
    maxSeats=max(len(x['columns']) for x in data['receivers']),receivers=a)
 except Exception as e:
  return dict(format=[a,b,c,r],status='generation-failed',error=str(e))
pending=[x for x in cases if tuple(x['format'][:3]) not in checked and not x['multi']]
assert len(pending)==93 and sum(x['format'][0] for x in pending)>2000
with concurrent.futures.ThreadPoolExecutor(max_workers=q.workers) as es:
 results=[]
 for row in es.map(emit,pending):
  print(json.dumps(row),flush=True)
  results.append(row)
(q.out/'MANIFEST.json').write_text(json.dumps(results,indent=2)+'\n')
if any(x['status']!='draft' for x in results):sys.exit(1)
