import numpy as np, pathlib,hashlib,sys
b=pathlib.Path(sys.argv[1]); s=pathlib.Path(__file__).parent
pins={f:hashlib.sha256((b/f).read_bytes()).hexdigest() for f in ['gale-actual-reuse-cert.npz','gale-nested-small-cert.npz','gale-nested-chart-cert.npz']}
assert pins=={'gale-actual-reuse-cert.npz':'094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a','gale-nested-small-cert.npz':'8aba771a275479e0e9c214a7b20b48639a680e50639bc02f21a130d29b08e730','gale-nested-chart-cert.npz':'5542f4f47b73a1a3bf36081918cdc5c18ac40f15474c6cf514a5e0998cdd6402'}
v=np.load(b/'gale-actual-reuse-cert.npz'); sm=np.load(b/'gale-nested-small-cert.npz'); ch=np.load(b/'gale-nested-chart-cert.npz')
bx=np.array([v[f'local_basis8_{t}'] for t in range(57)],dtype=np.int64)
for t in range(57):
    H=np.zeros((57,8),dtype=np.int64); p,f=np.asarray(ch[f'c{t}_cols']),np.asarray(ch[f'c{t}_free'])
    H[p,:]=(-ch[f'c{t}_left_inverse'].astype(np.int64) @ ch[f'c{t}_free_matrix'].astype(np.int64))%1009
    H[f,:]=np.eye(8,dtype=np.int64)
    assert np.array_equal(H,bx[t])
assert list(sm['rows'])==list(range(112))
assert list(sm['labels'])==list(v['labels8'][:14])
c=np.array([[int(i==j) for j in range(2)]+u for i,u in enumerate([[464,375,992,481,800,128,378,224,144,567,142,391],[692,798,564,610,297,869,186,738,89,607,253,290]])])
selected=np.array([[(c[r,t]*bx[t,e,w])%1009 for t in range(14) for w in range(8)] for r in range(2) for e in range(57)])[:112]
assert np.array_equal(selected,sm['selected'])
u=sm['inverse'][0].astype(np.int64); q=u@selected//1009
assert np.array_equal((u@selected)%1009,np.eye(112,dtype=np.int64)[0])
def pack(xs,n): return sum(int(x)<<(i*n) for i,x in enumerate(xs))
def array(xs): return '#['+','.join(hex(int(x)) for x in xs)+']'
for name,mapping in [('D8SharedHData1422',{'HWORDS':array([pack(h.flatten(),10) for h in bx])}),
                     ('D8SmallRelationRow01422',{'WORDS':array([pack(r,27) for r in selected]),'U':hex(pack(u,10)),'Q':hex(pack(q,17))})]:
 x=(s/(name+'.template')).read_text()
 for k,val in mapping.items(): x=x.replace('@'+k+'@',val)
 (s/(name+'.lean')).write_text(x)
(s/'INPUT-SHA256').write_text(''.join(f'{h}  {f}\n' for f,h in pins.items()))
