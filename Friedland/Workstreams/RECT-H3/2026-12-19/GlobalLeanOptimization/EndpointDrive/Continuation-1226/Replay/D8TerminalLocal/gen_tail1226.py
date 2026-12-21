from pathlib import Path
from hashlib import sha256
import json,sys
p,j,o=map(Path,sys.argv[1:])
assert sha256(p.read_bytes()).hexdigest()=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
data={}
which=''
dims={}
for line in p.open():
 if line.startswith('kernel '): which=line.strip()[7:]
 if which.startswith('window ') and line.startswith('mat basis '): dims[1+int(which.split()[1])]=int(line.split()[3])
 if which in ('window 60','slice 373','slice 374') and line.startswith('mat basis '):
  _,_,m,n,*xs=line.split();m,n=int(m),int(n);assert len(xs)==m*n
  data[which]=[list(map(int,xs[i*n:(i+1)*n])) for i in range(m)]
assert [dims[n] for n in (60,61,62)] == [4,3,0]
f=json.loads(j.read_text())
assert data['window 60'][44:]==f['B60tail']
assert data['slice 373']==f['Fresh373'] and data['slice 374']==f['Fresh374']
arr=lambda x:'#[ '+', '.join(map(arr,x))+' ]' if isinstance(x,list) else str(x)
T=(o/'D8TerminalTraceRead1226.template').read_text()
for k,v in data.items(): T=T.replace('@'+k+'@',arr(v))
assert '@' not in T
(o/'D8TerminalTraceRead1226.lean').write_text(T)
