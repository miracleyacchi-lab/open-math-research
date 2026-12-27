from pathlib import Path as P
import hashlib,json,fcntl,io,tarfile,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,v):
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
q=d/'original696-one-lane-heavy-queue.json';key=next(s.glob('U2ForTheTruePostmarkFourteen*RankTypeR2.lean')).stem
z=p/'future-ordinary-units'/key
assert 'Function expected at\n  le_sup_left' in (z/'strict.log').read_text()
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=q.read_bytes();items=json.loads(raw);names=[key]
 for _ in range(len(items)):
  for t in items:
   if any(m in names for m in t['requires']) and t['name']not in names:names.append(t['name'])
 assert len(names)==3, names
 mapping={n:n+'SupMemberR3' for n in names}
 rer=[];out={}
 for n in names:
  f=s/(n+'.lean');v=f.read_text()
  for k,w in mapping.items():v=v.replace('import '+k+'\n','import '+w+'\n')
  if n==key:
   assert v.count('hl (le_sup_left (Submodule.subset_span (Set.mem_range_self i)))')==1;v=v.replace('hl (le_sup_left (Submodule.subset_span (Set.mem_range_self i)))','hl (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i)))')
  put(s/(mapping[n]+'.lean'),v.encode());t=next(t for t in items if t['name']==n)
  out[mapping[n]]={'source':h(v.encode()),'preserved-original-source':h(f.read_bytes()),'requires':[mapping.get(m,m)for m in t['requires']]}
  rer.append(dict(name=mapping[n],priority=t['priority']+.002,action='warm',requires=out[mapping[n]]['requires']))
 put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);tmp=q.with_suffix('.true-sup-member-to-retain-same-rank-physical-criterion');tmp.write_text(json.dumps(items+rer,indent=2)+'\n');tmp.replace(q)
j=d/'ordinary-true-hyperplane-sup-membership-diagnostic-and-physical-three-source-SHA.json';put(j,(json.dumps(out,indent=2)+'\n').encode())
data={'fix.py':P(__file__).read_bytes(),'scope-source-and-parent-SHAs.json':j.read_bytes(),'previous-strict.log':(z/'strict.log').read_bytes(),'previous-strict.time':(z/'strict.time').read_bytes(),'NOTES.txt':b'Ordinary elaboration diagnostic: generic partially ordered le_sup_left cannot be applied to a membership without an explicit concrete submodule; use the actual submodule membership constructor. Same mathematical statement on every true mark, sender and receiver. Only new distinct physical dependency variants in the verification queue; prior source remains intact. No new acceptance at source stage.\n'}
for n in names:data['source/'+mapping[n]+'.lean']=(s/(mapping[n]+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();a=p/'H3-U2-Genuine-Original-Postmark-14-Dual-Section-Condition-Sup-Membership-R3-and-Two-Exact-Consumers-Source-After-Ordinary-Diagnostic-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(data.items()):t=tarfile.TarInfo(k);t.size=len(v);tf.addfile(t,io.BytesIO(v))
g=p/'git-u2-physical-sup-membership-R3';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(len(data),a.stat().st_size,h(a.read_bytes()))
