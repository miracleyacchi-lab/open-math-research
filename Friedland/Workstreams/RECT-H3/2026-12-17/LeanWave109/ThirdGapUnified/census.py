"""C only: audit the exact finite negative window from the pinned Lean definitions.
No donor mask, geometry or rank computation is performed."""
import re,sys
from collections import Counter
from pathlib import Path
from hashlib import sha256
pinned={
 'ThirdSegments107.lean':'1ffeb14847efdbcad6e081d3f106a1e27f39c891c02283b12c09746ac3aae74e',
 'ThirdSupplement108.lean':'d140096fda42002dbf614a0aafe166fef1afda4e874d9224c887d6b91d7082f3',
}
files={}
for p in map(Path,sys.argv[1:]):
 data=p.read_bytes()
 assert sha256(data).hexdigest()==pinned[p.name]
 files[p.name]=data.decode()
def spans(txt,pattern,is_extra):
 for match in re.findall(pattern,txt, re.M):
    v=tuple(map(int, match))
    a,p,l,u=v if not is_extra else (v[0],v[1],v[3],v[4])
    for m in range(l,u+1):yield a,2*m-p
orig=list(spans(files['ThirdSegments107.lean'],r'^  ⟨(\d+),(\d+),(\d+),(\d+),\[',False))
extra=list(spans(files['ThirdSupplement108.lean'],r'^  ⟨⟨(\d+),(\d+),(\d+),(\d+),(\d+),',True))
joint=[(9,9),(19,22),(20,20),(24,24)]
checked=set(orig+extra+joint)
assert (len(orig),len(extra),len(joint),len(checked))==(7995,95,4,8094)
known_four={(10,10),(11,16),(12,12),(12,14)}
def ceil(n,d):return (n+d-1)//d
def expected(a,b,c):return ceil(a*b*c,a+b+c-2)
negative={}
for a in range(9,116):
 upper=(3*a-1)*(2*a-1)//2 if a<25 else 695
 for b in range(a,upper+1):
    c=a+b+1
    L=a+b-2
    R=expected(a,b,c)
    E=a*b-R
    if R%a==0 or (a,b) in known_four or (b>=17 and R==ceil(a*(2*b+3),4)):
        continue
    idx=[s for s in range(a) if s*(L-s+1)<=E<(s+1)*(L-s)]
    assert len(idx)==1
    t,=idx
    if t*L<E:
        assert 4<=a<=b<c<(a-1)*(b-1)
        assert not (25<=a and 6*a<=b and 696<=b)
        negative[a,b]=(c,R,t)
assert checked<=negative.keys() and len(negative)==8606
left=sorted(negative.keys()-checked)
wing=[(a,b) for a,b in left if 13<=a<=24 and b<=64]
real_caps=sum(c+1 < (a-1)*(b-1) and R!=expected(a,b,c+1)
              for (a,b),(c,R,t) in negative.items() if (a,b) not in checked)
print('C_ONLY:',len(negative),'finite negative pairs; certified union count:',len(checked))
print('C_ONLY:',len(left),'remain in this predicate;',len(wing),
      'inside previously proved but separately imported Wing scope;',
      len(left)-len(wing),'elsewhere; literal strict caps:',real_caps)
print('C_ONLY: rows',sorted(Counter(a for a,b in left).items()))
print('C_ONLY: no H3-wide deficit count; no claim about the separate positive thin callback')
