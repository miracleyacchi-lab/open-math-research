import json
from pathlib import Path
def cd(n,d):return -(-n//d)
def profile(a,m):
    if a<9 or a%2==0 or m<a:return None
    h=(a-1)//2
    if (m-h)%2:return None
    q=(m-h)//2;r=cd(a*m*m,a+2*m-2);k=r-a*q
    d=4*k-a;N=a*h*h-k*(a+2*h-2)
    if not ((a+3)//4<=k<=a//3):return None
    assert q*d>=N
    return r,h,q,k,d,N
pairs=json.loads(Path(__file__).with_name('anchors.json').read_text())
hits=[(a,m,profile(a,m)) for a,m in pairs if profile(a,m)]
print('anchor hits',sorted(hits))
count=0;groups=0
for a in range(7,102,2):
    h=(a-1)//2
    for k in range((a+3)//4,a//3+1):
        d=4*k-a;N=a*h*h-k*(a+2*h-2)
        cells=[(i,u,v) for v in range(h) for u in range(h) for i in range(a) if not (u==v<k) and not (i<k and (u==i or v==i))]
        assert len(cells)==N
        for j in range(0,N,d):
            G=cells[j:j+d];assert len({i for i,u,v in G})==len(G);groups+=1
        count+=1
print('ordered core group profiles',count,'groups',groups)
count=0
for a in range(9,10002,2):
    h=(a-1)//2;dmax=4*(a//3)-a
    m=max(a,cd(a*(a-2)**2-dmax*(a-2),2*dmax))
    if (m-h)%2:m+=1
    for off in (0,2,10,10000):
        assert profile(a,m+off);count+=1
print('tail threshold arithmetic checks',count)
