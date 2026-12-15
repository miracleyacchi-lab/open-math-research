"""Exhaustive classification of finite exceptions based on logs + arithmetic.
Rank logs themselves are replayable via finite.py and extra_finite.py; this script
checks their completeness, not their underlying modular arithmetic."""
from pathlib import Path
from ast import literal_eval
from collections import defaultdict
import re
from finite import blocktypes
from complement import finite as orig
from extra import finite as extra
p=Path(__file__).parent
def readlogs(names):
    out=defaultdict(set)
    for name in names:
        for line in (p/name).read_text().splitlines():
            m=re.match(r'PASS (?:extra )?(\d+) (\d+) (\d+) .*? M (\([^)]*\)) seed (\d+) B,ord,deriv (\([^)]*\)) total (\d+)$',line)
            if not m:continue
            a,b,c=map(int,m.groups()[:3]);M=literal_eval(m[4]);ranks=literal_eval(m[6]);total=int(m[7])
            assert sum(ranks)==total and total==(a*b-sum(M))*((c)//(sum(M)-2*c))
            out[a,b,c].add(M)
    return out
origlogs=readlogs(['finite.log','finite3.log']);extralogs=readlogs(['extra_finite.log'])
origshapes=orig()
assert set(origlogs)=={z for v,t,z in origshapes}
for v,t,z in origshapes:assert origlogs[z]==set(blocktypes(2,v-1,z[2]))
print('PASS original',len(origshapes),'shapes',sum(map(len,origlogs.values())),'types')
def hartogs(z,relax):
    a,b,c,R,E,Y,*_=z
    K=R-2*c;P=c-K;h=(P+K-1)//K;L=a+b-2
    return a>=5 and b>=8 and P>=2*K and Y*h<=min(b-relax,L-Y) and (a-3)*(b-3)>=2*h+3 and (a-2)*(b-5)>=2*h
for v,j,z in extra():
    shape=z[:3]
    if shape in origlogs:kind='original-ray'
    elif shape in extralogs:
        assert extralogs[shape]==set(blocktypes(2,v-1,shape[2]));kind='extra exact block'
    elif z[5] in (3,5):kind='pinned whole Y='+str(z[5])
    elif hartogs(z,5):kind='old fiber-Hartogs'
    elif hartogs(z,4):kind='G57 improved fiber-Hartogs'
    else:raise AssertionError((v,j,z))
    print(shape,'v',v,'Y',z[5],kind)
assert sum(map(len,extralogs.values()))==15
print('PASS all reciprocal perfect-budget finite exceptions accounted for')
