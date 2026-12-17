from pathlib import Path
from collections import Counter
import hashlib
def ceil(x,y): return (x+y-1)//y
def candidate(a,b):
    L=a+b-2; c=L+3; R=ceil(a*b*c,L+c); E=a*b-R
    if R%a==0:return 'divisible',None
    if b>=17 and R==ceil(a*(2*b+3),4):return 'four',None
    s=1
    while s+1<a and (s+1)*(L-s)<=E:s+=1
    if E<=s*L:return 'canonical',None
    M=[(i+1)*R//a-i*R//a for i in range(a)]
    K=[b-m for m in M]; d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    e=[c-M[i]-M[i-1] for i in range(a)]
    X=[K[i]*e[i]-R+M[i]+M[i-1] for i in range(a)]
    if min(X)<0:return 'neg',None
    if set(d)!={1,2}:return 'bad',None
    T=sum(m*j for m,j in zip(M,d)); N2=sum(m for m,j in zip(M,d) if j==2)
    sig=T-sum(X); assert sig==R*L-c*E and sig>=0
    Z=[x+(i+1)*sig//a-i*sig//a for i,x in enumerate(X)]
    Q2=[z*N2//T for z in Z]; k=N2-sum(Q2)
    order=sorted(range(a),key=lambda i: (-(Z[i]*N2%T),i))
    mask=0
    for i in order[:k]:Q2[i]+=1; mask|=1<<i
    Q1=[z-2*q for z,q in zip(Z,Q2)]
    for cls,Q in enumerate([Q1,Q2],1):
        S=[m for m,j in zip(M,d) if j==cls]
        n=len(S); H=2*cls+1
        assert sum(S)==sum(Q)
        if n<4:return 'few',None
        if min(e)<H:return 'pp',None
        if min(S)<H*(ceil(a,n)+1) or min(Q)<2*H:return 'sm',None
        if sum(S)-H*(a+n-1)<max(max(S)+2*max(Q),2*max(S)+max(Q)):return 'hall',None
    if any(2*ceil(x,z)+3*ceil(y,z)>k for x,y,z,k in zip(Q1,Q2,e,K)):return 'load',None
    return 'transport',mask
freq=Counter(); masks=[]
for a in range(9,116):
    bound=(3*a-1)*(2*a-1)//2 if a<25 else 695
    for b in range(a,bound+1):
        f,m=candidate(a,b);freq[f]+=1
        if f=='transport':masks.append((a,b,m))
assert len(masks)==7995 and len({(a,b) for a,b,_ in masks})==7995
assert all(0<=m<1<<a and a<=54 for a,b,m in masks)
fn=Path('masks.tsv')
fn.write_text(''.join(f'{a}\t{b}\t{m}\n' for a,b,m in masks))
print('masks', hashlib.sha256(fn.read_bytes()).hexdigest(),fn.stat().st_size, sorted(freq.items()))
p=Path('checks');p.mkdir(exist_ok=True)
chunk=32
for offset in range(0,len(masks),chunk):
    n=f'{offset//chunk:03d}'
    records=masks[offset:offset+chunk]
    p.joinpath(f'ThirdPointwiseMaskChunk{n}.lean').write_text('import ThirdPointwiseMaskChecker102\n\nnamespace RectangularH3.ThirdGap.Pointwise\nset_option maxRecDepth 20000\nset_option maxHeartbeats 6000000\n'+
        f'def batch{n} : List Cert := [' + ',\n  '.join(f'⟨{a},{b},{mask}⟩' for a,b,mask in records)+']\n'+
        f'theorem batch{n}_checked : batch{n}.all check = true := by decide\n'+
        f'#print axioms batch{n}_checked\nend RectangularH3.ThirdGap.Pointwise\n')
