"""Audit the extended cases. Run with --replay to recompile and repeat completed cases."""
from pathlib import Path
from collections import Counter
import sys, subprocess, re, tempfile
base=Path(__file__).resolve().parent
raw=(base/'frontier.log').read_text()
runs={}
for record in ('\n'+raw).split('\nrun ')[1:]:
    cmd,rest=record.split('\n',1)
    key,st,src,*args=cmd.split()
    assert key not in runs
    n,L,H,*opt=map(int,args)
    assert 10<=n<=20
    lines=rest.splitlines()
    if src=='chains':
        assert opt==[0,1,0]
    else:
        assert src in ['prefix','extra']
        f,g,y,z=opt
        assert lines.pop(0)==f'first [{f},{g}) firstTail {y} secondTail {z}'
    assert lines.pop(0)==f'second [{L},{H}) part 0 mod 1 rem 0 third [0,18446744073709551615) fourth [0,18446744073709551615)'
    if st=='complete':
        assert re.fullmatch(rf'b {n} solutions 0 lasttests [0-9]+',lines.pop(0))
        for s in range(n,-1,-1):
            data=lines.pop(0).split()
            assert data[0:3]==['s',str(s),'nodes'] and data[4]=='trials' and data[6]=='hi'
            limits=list(map(int,data[7:]))
            assert len(limits)==s+1 and min(limits)>=0
            if s==n:
                assert int(data[3])==1 and max(limits)<1000
            if s==n-1: assert max(limits)<1000
        assert not lines
    elif st=='limit':
        assert lines[-1].startswith('UNRESOLVED ')
    else:
        assert st in ('stopped','pending') and not any(l.startswith('b ') for l in lines)
    runs[key]=st,src,args,rest.rstrip('\n')+'\n'
def ok(k,src,*a):
    st,actual,args,_=runs[k]
    assert st=='complete' and src==actual and list(map(int,args))==list(a)
for i in range(10,13):
    ok('no3-'+str(i),'prefix',i,3,1000,5,1000,0,0)
for i in range(13,17):
    ok('no35-'+str(i),'prefix',i,3,1000,7,1000,0,0)
    ok('b5-'+str(i),'extra',i,9,1000,5,7,0,0)
ok('b7s-13','extra',13,7,9,5,7,5,7)
ok('b9s-13','extra',13,7,9,5,7,9,0)
for l,h in [(3,7),(9,13),(15,1000)]:
    ok('r10-'+str(l),'chains',10,l,h,0,1,0)
ok('tencase-a','prefix',10,7,9,3,5,3,7)
ok('tencase-e','prefix',10,13,15,3,5,3,0)
print(dict(Counter(v[0] for v in runs.values())))
print('complete jobs:',*[k for k,v in runs.items() if v[0]=='complete'])
print('b=10..12 requires head 3. b=13..16 requires head 3 or heads 5 and 7.')
print('b=10 requires second head 7 or 13. For x1=y1=3, second head must be 7 with tail 13 or 25.')
if '--replay' in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        for kind in ['chains','prefix','extra']:
            src=base/'chains.cpp'
            if kind!='chains':
                src=Path(tmp)/(kind+'.cpp')
                src.write_bytes(subprocess.check_output([sys.executable,str(base/(kind+'.py'))]))
            exe=Path(tmp)/kind
            subprocess.run(['g++','-std=c++17','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
            for k,(st,impl,args,ref) in runs.items():
                if st=='complete' and impl==kind:
                    observed=subprocess.check_output([str(exe)]+args,text=True)
                    assert observed==ref,k
                    print('matched',k,flush=True)
assert __debug__
