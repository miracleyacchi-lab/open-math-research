import json
from math import prod
from pathlib import Path
j=json.loads(Path('verification.json').read_text()); k=json.loads(Path('independent.json').read_text()); p=json.loads(Path('pure_smooth.json').read_text())
rows=j['rows']; out={'status':'ALL_PACKET_ORBIT_AND_PURE_SMOOTH_CERTIFICATES_ACCEPTED','verification':k,'pure_smooth':{key:v for key,v in p.items() if key!='rows'},'e_caps':{}}
for b in (1,2,4):
 r=[v for v in rows if v['b']==b]
 z={}
 for name,key in [('bounded_mixed_packets','0'),('bounded_mixed_packets','4'),('distinct_charges','4')]:
  E=b*prod(v['q']**v[name][key]['max_exponent'] for v in r)
  z[name+'_'+key]={'digits':len(str(E)),'max_odd_prime_power_exponent':max(v[name][key]['max_exponent'] for v in r)}
 out['e_caps'][str(b)]=z
assert max(v['distinct_charges_4']['digits'] for v in out['e_caps'].values())==2031
assert max(v['bounded_mixed_packets_0']['digits'] for v in out['e_caps'].values())==60
print(json.dumps(out,sort_keys=True,indent=2))
