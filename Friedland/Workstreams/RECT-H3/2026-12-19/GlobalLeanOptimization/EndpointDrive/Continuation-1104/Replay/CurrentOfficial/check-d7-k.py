import hashlib,json,os,pathlib,sys
S,F=map(pathlib.Path,sys.argv[1:3])
roots=[pathlib.Path(p) for p in os.environ.get('LEAN_PATH','').split(':') if p]
pin_active={}
names=['Case3aD7Chart1031','Case3aD7Actual1031']+[f'Case3aD7Color{i}Cert1031' for i in range(8)]+['Case3aD7AllColours1031','Case3aD7FixedRank1031']
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
for name in names:
 obj=S/'obj'/(name+'.olean')
 src=S/(name+'.lean')
 assert obj.is_file() and src.is_file(), 'D7 input absent '+name
 match=None
 for q in F.glob(name+'-*/receipt.json'):
  j=json.loads(q.read_text())
  k=j['key']; hs=j['sha256']
  if j.get('kind')!='raw-pass' or k['module']!=name or k['source']!=sha(src) or hs.get(obj.name)!=sha(obj): continue
  assert k['lean_toolchain']=='3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71'
  assert k['lake_manifest']=='a8f7a59ad4f2d872ce304f94bb81425ada5364d101015174853a3f47845a0225'
  assert all(j[p]['exit']==0 for p in ('strict','axioms','kernel'))
  assert all(sha(q.parent/f)==digest for f,digest in hs.items())
  for dep,digest in k['inputs'].items():
   active=next((r/dep for r in roots if (r/dep).is_file()),None)
   assert active is not None and sha(active)==digest, ('active D7 dependency differs',name,dep,active,digest)
   pin_active[active]=digest
  match=q;break
 assert match is not None, 'D7 must have a matching full K receipt: '+name
 for p in (obj,src,match): print(f'{sha(p)}  {p}')
for p,digest in sorted(pin_active.items()): print(f'{digest}  {p}')
