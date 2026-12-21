"""Generate cap-22 1224 successor only after exact 1192 join + prefix acceptance.
Translate accepted checked-module layout, not old unsplit source or numerals.
Never run Lean. All numeral replacements use original pinned numerical recipe.
"""
from pathlib import Path
from time import monotonic
import hashlib,json,os,re,runpy,sys
t0=monotonic(); o=Path('h3-publish-2123/G29/Next1192')
p=Path(sys.argv[1]); assert not p.exists(),p
for m in ('G29C1192Actual','G29C1192Prefix'):
 s=o/'Source'/(m+'.lean')
 assert (o/'log'/(m+'.accepted')).read_text().split()==[hashlib.sha256(s.read_bytes()).hexdigest(),'strict22-independent']
 assert (o/'obj'/(m+'.olean')).stat().st_size>0
 for digest,name in (ln.split() for ln in (o/'log'/(m+'.SHA256')).read_text().splitlines()):
  assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==digest,name
base=next(Path('h3-restored-v4').glob('Friedland/**/ImplementationFirstFullQueues'))
f=Path('h3-g29-rehydrate/arithmetic-input/split_0_1_0.json')
assert hashlib.sha256(f.read_bytes()).hexdigest()=='f091df61d60673e549db87a0dde698d0cddb7cb81d0a9bafbf9a459d4cc0648a'
num=lambda s,k:int(re.search(fr'^def {k} : Nat := (0x[0-9a-f]+)$',s,re.M)[1],16)
r=json.loads(f.read_bytes()); n=r['n']; at=1192
d=(o/'Source/G29C1192Data.lean').read_text()
last=num(d,'lastTape')
assert n==1041 and len(r['moments'])==2082 and last>>(10*n)==0
r['v']=[(last>>(10*k))%1024 for k in range(n)]
r['moments']=r['moments'][at:]+r['moments'][:at]
off,b=next(runpy.run_path(str(base/'Replay/stream_batches.py'))['replay'](r,32,0))
assert off==0 and b['batch']==32 and b['start']==r['v']
b['offset']=at
# No oversized tape literal is constructed; generate only at word-chunk sizes.
nums={'1128':'1160','1160':'1192','1192':'1224'}
phr={'first_one_thousand_one_hundred_sixty_actual_joined':'first_one_thousand_one_hundred_ninety_two_actual_joined',
     'first_one_thousand_one_hundred_ninety_two_actual_joined':'first_one_thousand_two_hundred_twenty_four_actual_joined'}
at0=re.compile('0x[0-9a-f]+|'+'|'.join([*phr,*nums]))
def shift(s):return at0.sub(lambda m:(nums|phr).get(m[0],m[0]),s)
states=[int(v,16) for v in b['state_t']]; carries=[int(v,16) for v in b['carry']]
pack=lambda ar,w:sum(a<<(w*k) for k,a in enumerate(ar))
vals={k:sum(b['u'][j]*(states[j]%(1<<1024)) for j in range(k,min(k+64,n))) for k in range(0,n,64)}
assert sum(vals.values())==int(b['observer'],16)+1009*int(b['observer_carry'],16)
old=json.loads((o/'BATCH.json').read_bytes())
oldst=[int(v,16) for v in old['state_t']]
assert old['offset']+old['batch']==at
assert old['end']==r['v']==b['start']
assert len(states)==len(carries)==n
assert all(0<=x<1<<1056 for x in states) and all(0<=x<1<<1024 for x in carries)
assert all(0<=x<1009 for x in b['end'])
ov=[sum(old['u'][j]*(oldst[j]%(1<<1024)) for j in range(k,min(k+64,n))) for k in range(0,n,64)]
nv=list(vals.values()); replacements={}
for k in range(len(ov)):
 for z in range(k+1,len(ov)+1):
  oldhex=hex(sum(ov[k:z])); newhex=hex(sum(nv[k:z]))
  assert replacements.setdefault(oldhex,newhex)==newhex
p.mkdir(); (p/'Source').mkdir(); (p/'obj').mkdir(); (p/'log').mkdir()
q=(o/'QUEUE').read_text().splitlines()
assert len(q)==len(set(q)),q
def rw_words(s):
 for label,ar,width in [('state',states,1056),('carry',carries,1024)]:
  s=re.sub(fr'^def {label}Word(\d+) : Nat := 0x[0-9a-f]+$',lambda m:f'def {label}Word{m[1]} : Nat := {pack(ar[int(m[1]):int(m[1])+16],width):#x}',s,flags=re.M)
  s=re.sub(fr'^def {label}Raw0 : List Nat := .*$',f'def {label}Raw0 : List Nat := [{", ".join(hex(a) for a in ar[:16])}]',s,flags=re.M)
 return s
for m in q:
 s=(o/'Source'/(m+'.lean')).read_text()
 s=rw_words(shift(s))
 for k, v in {'momentsPacked':b['observer'],'observerCarry':b['observer_carry'],'lastTape':hex(pack(b['end'],10))}.items():
  s=re.sub(fr'^def {k} : Nat := 0x[0-9a-f]+$',f'def {k} : Nat := {v}',s,flags=re.M)
 s=re.sub(r"(theorem obsSubtotal(\d+) :\n\s+.*? = )0x[0-9a-f]+",lambda h:h[1]+hex(vals[int(h[2])]),s)
 # Same explicit partitions and algebra; fresh combined literal witnesses
 # are consumed only by new Lean strict+K acceptance, never by this renderer.
 if 'ObserverAll' in m or 'ObsMerge' in m:
  s=re.sub(r'0x[0-9a-f]+',lambda h:replacements.get(h[0],h[0]),s)
 if m=='G29C1192Prefix':
  # Generate the public Prefix source from the old skeleton with a fresh 32-digit check.
  a=[int(b['observer'],16)//(2**32)**k%(2**32) for k in range(32)]
  rpacked_path=Path('h3-g29-rehydrate/next-pivot/G29Small01LeftPolyTapes.lean')
  rpacked=num(rpacked_path.read_text().replace(': ℕ :=',': Nat :='),'packedmoments')
  assert all(rpacked//(2**40)**(at+k)%(2**40)==a[k] for k in range(32))
 f=p/'Source'/(shift(m)+'.lean')
 f.write_text(s)
 assert f.stat().st_size <= 512*1024,f
(p/'BATCH.json').write_text(json.dumps(b))
(p/'QUEUE').write_text(''.join(shift(m)+'\n' for m in q))
(p/'GENERATED-SHA256').write_text(''.join(f'{hashlib.sha256(x.read_bytes()).hexdigest()}  {x.relative_to(p)}\n' for x in sorted((p/'Source').glob('*.lean'))))
runner=(o/'single.sh').read_text()
assert p.is_relative_to(Path.cwd()) if p.is_absolute() else True
rel=p.relative_to(Path.cwd()) if p.is_absolute() else p
runner=runner.replace('o="$p/h3-publish-2123/G29/Next1192"',f'o="$p/{rel}"')
runner=runner.replace('export LEAN_PATH="$o/obj:', 'export LEAN_PATH="$o/obj:$p/h3-publish-2123/G29/Next1192/obj:')
(p/'single.sh').write_text(runner)
(p/'run-all.sh').write_text(f"""#!/bin/bash
set -euo pipefail
d={rel}
exec 7<h3-g29-rehydrate/left32-continuation.lock
flock -n 7 || exit 75
while IFS= read -r m; do bash "$d/single.sh" "$m"; done < "$d/QUEUE"
""")
print(f'generated only; no proofs were accepted; {monotonic()-t0:.3f}s')
