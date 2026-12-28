from pathlib import Path as P
import json,hashlib
D=P(__file__).resolve().parent
mat=[]
for h in range(17):
 row={}
 for j in range(1,5):
  l=h if j>2 else 17+h//3 if h<15 else None
  if l is not None: row.setdefault(l,[]).append(j)
 assert sum(sum(z)for z in row.values())<=10
 mat.append(row)
res=[]
for l in range(22):
 ss=[k[l]for k in mat if l in k];M=sum(max(x)+1 for x in ss);P0=sum(map(sum,ss));assert M<=9 and P0>=7;res.append([l,M,P0])
f=next(D.glob('ActualOriginalJ81Rank173*.lean'))
(D/'physical-173-direct-routes-and-audit-not-yet-Lean-accepted.json').write_text(json.dumps(dict(source=f.name,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),a=17,b=19,c=39,r=173,heavy_count=17,light_count=22,heavy_stock=5,light_stock=4,inputs=mat,receivers=res,normal_original_finite_box_nonhit=False,formal_grid_accepted=False),indent=2)+'\n')
