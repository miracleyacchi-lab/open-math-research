from pathlib import Path as P
import numpy as np,io,json,hashlib,sys
d=P(sys.argv[1]); save=P(sys.argv[2]) if len(sys.argv)>2 else None; H=lambda b:hashlib.sha256(b).hexdigest(); m=json.loads((d/'all-original-projections-and-matrix-shapes.json').read_text()); count=0
if save:save.mkdir(exist_ok=True,parents=True)
for t,g in m['numeric_product_graph'].items():
 a={}
 for k,h in g.items():
  b=(d/'matrix'/h).read_bytes();assert H(b)==h;a[k]=np.load(io.BytesIO(b),allow_pickle=False)
 assert np.array_equal(a['left'].astype('int64')@a['right'].astype('int64')%1009,a['res']),t
 buf=io.BytesIO();np.savez_compressed(buf,res=a['res'],left=a['left'],right=a['right']);raw=buf.getvalue();assert H(raw)==m['catalog'][t]['sha256'],t
 if save and not (save/(t+'.npz')).exists():(save/(t+'.npz')).write_bytes(raw)
 count+=1
assert count==180
print('verified original finite-field products:',count,'unique matrices:',m['unique_matrices'],'not a Lean acceptance')
