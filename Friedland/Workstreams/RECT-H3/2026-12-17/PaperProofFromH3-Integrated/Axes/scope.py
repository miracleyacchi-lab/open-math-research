#!/usr/bin/env python3
"""Index checks only: do NOT infer modular rank from a rank-log metadata row."""
import sys, subprocess, collections, hashlib
repo = sys.argv[1]
root = 'Friedland/Workstreams/RECT-H3/2026-12-16'
s7 = 'b505b83240697dd4a9fd9153709471ad18f56122:seven-eight-closure'
s9 = '5c58829710602c07debca018ee104c7769434c83:nine-ten-and-core-fans'
s11 = '43bae3607abe7242e4c23cc53e7fd4f7fe8072a9:eleven-hundred-and-fourth-gap'
s12 = '1660eff1a996e3ec08a68beabc19a621409667b0:twelve-sixtyfive-and-seam-atlas'
st = '86a6ee8426471beec4089b22aa4eda229bd8e4aa:first-gap-and-widthfree-third'
def read(loc, name):
    sha,d = loc.split(':')
    return subprocess.check_output(['git','-C',repo,'show', f'{sha}:{root}/{d}/{name}'])
def crit(a,b,c):
    L=a+b-2
    R=(a*b*c+c+L-1)//(c+L)
    E=a*b-R
    assert E==a*b*L//(c+L)
    return R,E
def getlog(loc, name, axis):
    raw=read(loc,name)
    rows=[tuple(map(int,line.split())) for line in raw.splitlines()]
    seen=set(); live=[]
    for a,b,c,E,seed,lag,front,ncol in rows:
        L=a+b-2
        assert a==axis and a<=b<c<(a-1)*(b-1) and c>L
        assert E==crit(a,b,c)[1] and ncol==c*(E-L)>0
        assert (a,b,E) not in seen and seed>0 and lag>=0 and front>0
        seen.add((a,b,E))
        if c>=L+5: live.append((a,b,c))
    print(f'{loc}/{name}: rows={len(rows)}, live={len(live)}, early={len(rows)-len(live)}, sha256={hashlib.sha256(raw).hexdigest()}')
    return rows,live
for a,n in ((7,'seven.log'),(8,'eight.log')):
    rows,live=getlog(s7,n,a)
    ends={}
    live_triples=0
    for b in range(a,78):
      L=a+b-2
      for c in range(L+1,(a-1)*(b-1)):
        _,E=crit(a,b,c)
        if E>2*b:
            ends[a,b,E]=c
            live_triples+=c>=L+5
    assert ends=={(a,b,E):c for a,b,c,E,*_ in rows}
    print(f'a={a} BAND all fixed-R maxima match independent enumeration; live triples={live_triples}')
for a,n,loc in ((9,'nine.log',s9),(10,'ten.log',s9),(11,'eleven.log',s11),(12,'twelve.log',s12)):
    rows,_=getlog(loc,n,a)
    for a,b,c,E,*_ in rows:
        R,_=crit(a,b,c)
        L=a+b-2
        assert (R-1)*L//(E+1)+1<=c<=R*L//E and E>3*b
        if a<=10: assert b<=64
        if a==11: assert b<=69 and c>=L+3
        if a==12: assert b<=64 and c>=L+5 and (b<=61 or c<=2*L-6)
rows,active_extra=getlog(s7,'extra.log',7)
assert len(rows)==36 and set(active_extra)=={(7,78,88),(7,80,90)}
rows,active_ten=getlog(st,'ten.log',10)
assert set(active_ten)=={(10,65,116),(10,67,119),(10,68,122)}
for a,b,c in active_ten:
    L=a+b-2
    assert 65<=b<600 and 5<=c-L and 4*(c-L)<=3*b and crit(a,b,c)[1]>3*b
ladder=[]
for line in read(s11,'seven11.log').decode().splitlines():
    a,b,c,_,R,_,unmet,_,slack=line.split()
    a,b,c,R,unmet,slack=map(int,(a,b,c,R,unmet,slack))
    L=a+b-2
    assert a==11 and 70<=b<600 and L+3<=c<=2*L-6
    assert R==crit(a,b,c)[0] and unmet<=0 and slack>0
    if c>=L+5: ladder.append((a,b,c))
assert ladder==[(11,78,92),(11,181,196),(11,183,198),(11,185,200)]
print('EXTRA active',sorted(active_extra),'TEN interior active',sorted(active_ten),'ELEVEN ladder active',ladder)
print('PASS: exact integer scopes and pinned endpoints, not a rank calculation.')
