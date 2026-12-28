from pathlib import Path
import hashlib,struct,json
from functools import cache
D=Path(__file__).resolve().parent
pins=json.loads((D/'point-and-parent-dependencies.json').read_bytes())['available_actual_object_shas']
out={}
for m in ('H3Forward16_17_37_148_5_20','H3Forward16_17_37_148_6_24','H3More'):
 b=(Path('/tmp/h3-1228-shared-selected')/(m+'.olean')).read_bytes();assert hashlib.sha256(b).hexdigest()==pins[m]['object']
 q=lambda i:struct.unpack_from('<Q',b,i)[0];base=q(80);off=lambda i:q(i)-base;r=off(88);N=off(r+16);C=off(r+24)
 @cache
 def nm(p):
  if p==1:return ''
  u=p-base;t=b[u+7];assert t in(1,2);prev=nm(q(u+8));v=off(u+16);s=b[v+32:v+32+q(v+8)-1].decode()if t==1 else str(q(u+16)>>1);return '.'.join(filter(None,[prev,s]))
 @cache
 def expr(u):
  t=b[u+7]
  if t==4:return nm(q(u+8))
  if t==5:
   e=expr(off(u+8));f=expr(off(u+16));return e+[f]if isinstance(e,list)else [e,f]
  if t==9:
   v=off(u+8);return ('nat',q(v+8)>>1)if b[v+7]==0 else ('lit',b[v+7]);
  return ('expr-tag',t)
 for i in range(q(N+8)):
  n=nm(q(N+24+8*i));
  if n not in [m+'.physical','FACombo.grid_16_17_37_148']:continue
  dec=off(C+24+8*i);assert b[dec+7]==2;value=off(dec+8);structInfo=off(value+8);type_=expr(off(structInfo+24));out[n]={'module':m,'object_sha256':pins[m]['object'],'type_syntax':type_};print(n,type_)
(D/'observed-original-declaration-type-expressions-not-a-kernel-check-dec28.json').write_text(json.dumps(out,indent=2)+'\n')
