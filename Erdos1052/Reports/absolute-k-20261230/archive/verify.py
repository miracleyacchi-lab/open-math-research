"""Check the supplied outputs and exact witnesses. Pass --rerun to repeat the enumerations."""
from pathlib import Path
import re, sys, subprocess, tempfile, hashlib
from math import prod, isqrt
from fractions import Fraction
import os
if not __debug__: raise SystemExit("Run without -O")
os.chdir(Path(__file__).resolve().parent)
known=[6,60,90,87360,146361946186458562560000]
def factors(t):
    v={}
    for p in range(2,isqrt(t)+1):
        if p*p>t:break
        while t%p==0:t//=p;v[p]=v.get(p,0)+1
    if t>1:v[t]=1
    return v

def check_run(s):
    sols=[]
    counts={}
    for line in s.splitlines():
        w=line.split()
        if w[0]=='solution':
            _,r,n,ea,_,*ts=w
            a=int(ea.split('=')[1]);n=int(n);ts=list(map(int,ts))
            assert a>0 and ts==sorted(ts) and len(ts)==int(r)
            assert prod(ts)*2**a==n and prod([x+1 for x in ts])*(2**a+1)==2*n
            assert all(t>1 and t%2==1 and len(factors(t))==1 for t in ts)
            assert len({next(iter(factors(t))) for t in ts})==len(ts)
            sols.append(n)
        else:
            assert w[0].startswith('r=') and w[3]=='OPEN=0'
            r=int(w[0][2:]);assert r not in counts
            counts[r]=int(w[1].split('=')[1])
            assert int(w[2].split('=')[1])=={1:1,2:2,4:1,11:1}.get(r,0)
    assert sorted(sols)==known and list(counts)==list(range(1,12))
    return sum(counts.values())

def check_chains(n):
    f=factors(n)
    a=f[2];E=2**a
    K=sum(f.values())-2*len(f)+3
    odd={p**e for p,e in f.items() if p!=2}
    heads=sorted(x for x in odd if (x+1)//2 not in odd)
    pairs=[]
    for x in heads:
        y=x
        while 2*y-1 in odd:y=2*y-1
        pairs.append((x,y))
    assert len(heads)+sum(factors(E+1).values())<=2*K
    def oddpart(x):return x//(x&-x)
    assert (E+1)*prod(oddpart(x+1) for x,y in pairs)==prod(y for x,y in pairs)
    R=Fraction(1); opened=set(); closed=set();delta=0
    events=sorted([(x,0,i) for i,(x,y) in enumerate(pairs)]+[(y,1,i) for i,(x,y) in enumerate(pairs)]+[(E,2,0)])
    B=max(8*len(events),3**f.get(3,0))
    for z,j,i in events:
        N=(E+1)**delta*prod(pairs[k][0]+1 for k in opened|closed)
        D=E**delta*prod(pairs[k][0]-1 for k in opened)
        for k in closed:
            y=pairs[k][1]
            from math import gcd
            D*=y//gcd(y,N)
        assert D%R.denominator==0 and z<=B*D
        if j==0:opened.add(i);R*=Fraction(z+1,z-1)
        if j==1:opened.remove(i);closed.add(i);R*=Fraction(z-1,z)
        if j==2:delta=1;R*=Fraction(E+1,E)
    assert R==2
    print("Exact witness",n,"a",a,"r",len(odd),"b",len(heads),"K",K)

for n in known:check_chains(n)
for fn,total in [('c2.out',474451),('rcheck.out',474843)]:
    assert check_run(Path(fn).read_text())==total
    print("Log",fn,total,"nodes. No open branch.")
if '--rerun' in sys.argv:
    for stem in ['split21','threefree','threefree_alt']:
        s=subprocess.check_output([sys.executable,stem+'.py'],text=True)
        assert s==Path(stem+'.log').read_text()
        print("Reproduced",stem,flush=True)
    with tempfile.TemporaryDirectory() as td:
        for src,log in [('count2.cpp','c2.out'),('rcheck.cpp','rcheck.out')]:
            opts=['-O2'] if src=='count2.cpp' else ['-O3','-fsanitize=undefined','-fno-sanitize-recover=all']
            exe=str(Path(td)/'test')
            subprocess.run(['g++','-std=c++17',*opts,src,'-lgmpxx','-lgmp','-o',exe],check=True)
            run=subprocess.run([exe,*map(str,range(1,12))],text=True,capture_output=True,check=True)
            assert not run.stderr,run.stderr[:1000]
            assert check_run(run.stdout)>0
            def striptime(s):return re.sub(r'cpu=[^ ]+','cpu=*',s)
            assert striptime(run.stdout)==striptime(Path(log).read_text())
            print("Reproduced",src,flush=True)
    print("All enumerations repeated successfully.")
else:
    print("Log and witness checks passed. Use --rerun for exhaustive checks.")
