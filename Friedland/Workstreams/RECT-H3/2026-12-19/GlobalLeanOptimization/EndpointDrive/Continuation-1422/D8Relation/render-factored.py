import numpy as np, pathlib, hashlib, sys
base=pathlib.Path(sys.argv[1]); path=pathlib.Path(__file__).parent
assert hashlib.sha256((base/'gale-actual-reuse-cert.npz').read_bytes()).hexdigest()=='094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a'
assert hashlib.sha256((base/'gale-nested-small-cert.npz').read_bytes()).hexdigest()=='8aba771a275479e0e9c214a7b20b48639a680e50639bc02f21a130d29b08e730'
d=np.load(base/'gale-actual-reuse-cert.npz'); sm=np.load(base/'gale-nested-small-cert.npz')
assert list(sm['rows'])==list(range(112))
U=np.pad(sm['inverse'][0],(0,2)).astype(np.int64).reshape(2,57)
L=np.array([[1,0,464,375,992,481,800,128,378,224,144,567,142,391],
            [0,1,692,798,564,610,297,869,186,738,89,607,253,290]])
Q=[]
for t in range(14):
 h=d[f'local_basis8_{t}'].astype(np.int64); p=((L[:,t]@U)%1009)@h
 assert (p%1009).tolist()==[int(t==0 and j==0) for j in range(8)]
 Q.append(p//1009)
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
assert max(max(q) for q in Q)<2**17
name='D8SmallRelationFactoredRow1422'
(path/(name+'.lean')).write_text((path/(name+'.template')).read_text().replace('@U@',pack(U.flatten(),10)).replace('@Q@','#['+','.join(pack(q,17) for q in Q)+']'))
