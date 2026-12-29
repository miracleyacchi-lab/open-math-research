from pathlib import Path
import re, collections, ast, hashlib
S=Path('.')
a0,b0=25,100
aCount=collections.Counter()
def rows(f):
    return [list(map(int,l.split())) for l in (S/f).read_text().splitlines()]
def top(a,b,r):
    return min((a-1)*(b-1)-1,r*(a+b-2)//(a*b-r))
def expect(a,b,c):
    return (a*b*c+a+b+c-3)//(a+b+c-2)
def test(a,b,c,r,k,v):
    assert 25<=a<=47 and 4*a<=b<440 and r==expect(a,b,c) and top(a,b,r)==c
    assert 2<=k<=a-3 and a not in (2*k,2*k+1,2*k+2)
    assert len(v)==a and min(v)>=0 and max(v)<2048
    M=[(i+1)*r//a-i*r//a for i in range(a)]
    for i in range(a):
        g=(i+k)%a
        m,n,G,H,T=M[i],M[i-1],M[g],M[g-1],M[(g+1)%a]
        d=m+M[(i+1)%a]-b;e=n+m-b
        assert 2<=d<min(b-G,b-T) and e>=2
        u,w=v[i],v[i-1]
        q,s=divmod(u,d); t=w%e
        pi=max(0,m-q); qj=(w+e-1)//e
        pc=max(0,m-(u+d-1)//d);pd=max(0,n-qj)
        h=b-G;ell=c-G-H
        need=max(0,pi*(d+1)-s)+w+qj; vol=h*ell
        de=vol-need
        assert h+3<=pc and (not s or 2*d-s<=pc)
        assert qj+1<=ell and pi*(d+1)<=h*(ell-qj)
        assert 0<=de<=max(0,r-G-H-pi-qj)
        if not t:assert (a-3)*h<=de
        else: assert (a-4)*h+pd<=de and pd+max(0,h-max(0,pd-(e-t)))*ell<=de
D=set()
for a,b,c,r,k,*v in rows('drows'):
    test(a,b,c,r,k,v)
    D.add((a,b,c))
assert len(D)==86260
late=set(tuple(t[:3]) for t in rows('late'))
assert len(late)==95 and not (D&late)
assert len([v for v in rows('late') if v[6]<20])==33
extraText=next(x for x in Path('FC959.lean').read_text().splitlines() if x.startswith('def extra '))
assert late==set(ast.literal_eval(extraText.split(':= ')[-1]))
low=collections.Counter(); widths=collections.Counter();high=collections.Counter()
catalogue={(a,b) for a in range(25,48) for b in range(4*a,440)}
chosen=set(); paid=set();found=set()
for h,g in zip(rows('hrows'),rows('lrows'),strict=True):
    assert h[:3]==g[:3]
    a,b,t,*u=h;l=a+b-2;x=3*b+1
    assert (a,b) in catalogue and (a,b) not in found
    found.add((a,b))
    for y,j,style in zip(u[::3],u[1::3],u[2::3],strict=True):
        assert x<=y and 0<=style<=3
        if j==0:assert a*b*l//x==a*b*l//(y+1)
        high[style]+=1;x=y+1
    assert a*b*l<x*(t+1+l)
    x=l+28
    for k,y in zip(g[3::2],g[4::2],strict=True):
        assert x<=y<=t and 0<=k<=8
        if k>=5:assert x==y
        if k==7:chosen.add((a,b,x))
        if k==8:paid.add((a,b,x))
        low[k]+=1;widths[k]+=y-x+1;x=y+1
    assert x==max(l+28,t+1)
assert chosen==D and paid==late and catalogue==found
idx=set();nc=0
for line in Path('dpindex').read_text().splitlines():
    a,b,n,mask,num,module=line.split()
    a,b,n,mask,num=int(a),int(b),int(n),int(mask,16),int(num)
    assert num==mask.bit_count()
    for i in range(b,b+n):
        assert (a,i) not in idx
        idx.add((a,i))
    nc+=1;aCount[a]+=n
assert nc==973 and idx==catalogue
a,b,c,r,l,e,*_=next(x for x in rows('late') if x[:3]==[27,193,433])
assert (r,e,l)==(3466,1745,218)
out=[]
for w in range(18,l):
    for p in range(w,e+1):
        d=max(0,1+r*w-c*p)
        if d+(p-w)*(l-w)<=w*(e-p) and d+10*(l-w)*(p-w)<=p*(e-p):
            out.append((w,p,d))
assert out==[(216,1727,866)]
print('Exact rectangle coverage',len(idx),'batches',nc)
print('DP witnesses and independent pointwise lane checks',len(D),sum(t[0] for t in D))
print('Upper intervals',sum(high.values()),dict(sorted(high.items())))
print('Lower intervals',sum(low.values()),dict(sorted(low.items())))
print('Lower widths',sum(widths.values()),dict(sorted(widths.items())))
print('95 explicit points matched against literal Lean list.')
print('Survivors of (49) and (50) under w >= 18:',out)
