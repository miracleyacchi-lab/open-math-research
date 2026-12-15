"""Check finite arithmetic complement and both exact certificate logs."""
import json
from pathlib import Path
x=json.load(open('center_gate_replay.json'))
assert x['classes']==893 and x['certified']==870 and len(x['remaining'])==47
prior=set(tuple(z) for z in x['remaining'])
a=5
for b in range(a,a*a):
 L=a+b-2; E=L+b-1; r=a*b-E
 for c in range(max(b+1,(r-1)*L//(E+1)+1),min((a-1)*(b-1)-1,r*L//E)+1):
  prior.add((a,b,c))
seen=set()
total=0
for p in ('center_primal_gale.log','center_small_gale.log'):
 for line in Path(p).read_text().splitlines():
  z=json.loads(line)
  a,b,c=(z[x] for x in 'abc')
  L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
  assert E-L==b-1 and z['radial_rank']==r and z['gale_rows']==r-c
  assert z['pair_normal_dim']==b-1
  assert z['normal_array_rank']==z['normal_cols']==r*(b-1)
  assert z['normal_rows']==(r-c)*E
  seen.add((a,b,c)); total+=z['normal_array_rank']
assert seen==prior and len(seen)==73
print('Exact gate replay: 893 periodic classes, 870 bounded layout certificates.')
print('GF4 pair/Gale: 73 remaining formats, total normal array rank',total)
print('PASS: all finite center cases are certified, no finite-field extrapolation.')
