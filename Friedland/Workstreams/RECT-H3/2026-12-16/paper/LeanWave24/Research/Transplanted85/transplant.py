import importlib.util,json,math,hashlib,sys
from pathlib import Path
sp=importlib.util.spec_from_file_location('proto',Path(__file__).with_name('prototype_base.py'))
m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
w=json.loads(Path(sys.argv[1]).read_text())
m.A,m.B,m.C=w['local'];m.I,m.J=w['blocks'];m.S=len(w['slots']);m.ROWS=m.A*m.B*m.C;m.COLS=m.S*(m.A+m.B*m.I+m.C*m.J)
l=math.lcm(m.I,m.J)
for k in range(1,300):
 p=k*l+1
 if p<3 or any(not p%d for d in range(2,math.isqrt(p)+1)):continue
 m.P=p
 M=m.prototype(w); piv=m.pivots(M)
 if len(piv)!=m.ROWS:continue
 roots=[next(r for r in range(1,p) if pow(r,order,p)==1 and len({pow(r,t,p) for t in range(order)})==order) for order in (m.I,m.J)]
 w.update(p=p,pivot_columns=piv,matrix_sha256_le_i64=hashlib.sha256(M.astype('<i8').tobytes()).hexdigest(),primitive_roots=roots)
 dst=Path('witness-'+'-'.join(map(str,w['shape']))+'.json')
 dst.write_text(json.dumps(w,sort_keys=True,indent=2)+'\n');print(dst,p,roots,flush=True);break
else: raise SystemExit('no prime')
