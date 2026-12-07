#!/usr/bin/env python3
"""Fresh exact complete original Jacobians for the four remaining small-axis dependencies."""
from pathlib import Path
import hashlib
import json
import subprocess
import time
from independent import gen

HERE=Path(__file__).resolve().parent

def factors(a,m,p,seed):
    r=(a*m*m+a+2*m-3)//(a+2*m-2)
    rng=gen(seed,p); seen=set(); pts=[]
    while len(pts)<r:
        x=[next(rng) for _ in range(a)]
        if not any(x): continue
        inv=pow(next(v for v in x if v),-1,p)
        norm=tuple(v*inv%p for v in x)
        if norm in seen: continue
        seen.add(norm)
        y=[next(rng) for _ in range(m)]
        z=[next(rng) for _ in range(m)]
        if not any(y) or not any(z): continue
        pts.append((x,y,z))
    return r,pts

def rank_high(a,m,p,pts):
    """Literal columns and high-pivot Python integer elimination, no reduced geometry."""
    basis={}
    for x,y,z in pts:
        for arm in range(3):
            count=a if arm==0 else m
            for v in range(count):
                one=two=0
                if arm==0:
                    entries=(((v*m+j)*m+k,y[j]*z[k]%p) for j in range(m) for k in range(m))
                elif arm==1:
                    entries=(((i*m+v)*m+k,x[i]*z[k]%p) for i in range(a) for k in range(m))
                else:
                    entries=(((i*m+j)*m+v,x[i]*y[j]%p) for i in range(a) for j in range(m))
                for idx,c in entries:
                    if c==1: one |= 1<<idx
                    elif c==2: two |= 1<<idx
                while one|two:
                    lead=(one|two).bit_length()-1
                    if lead not in basis:
                        basis[lead]=(one,two) if (one>>lead)&1 else (two,one)
                        break
                    c,d=basis[lead]
                    if p==2:
                        one ^= c
                    else:
                        if (one>>lead)&1: c,d=d,c
                        az=~(one|two); cz=~(c|d)
                        one,two=(one&cz)|(az&c)|(two&d),(two&cz)|(az&d)|(one&c)
    return len(basis)

def main():
    output=[]
    for a,m in ((4,4),(4,5),(8,33),(8,34)):
        success=False
        for seed in range(20261207,20261219):
            p=3;r,pts=factors(a,m,p,seed)
            name=f'extra_a{a}_m{m}_p{p}_seed{seed}.txt'
            data=(f'{a} {m} {r} {p}\n'+'\n'.join(' '.join(map(str,x+y+z)) for x,y,z in pts)+'\n').encode()
            file=HERE/name;file.write_bytes(data)
            begin=time.monotonic()
            proc=subprocess.run([str(HERE/'read_factors'),str(file)],text=True,capture_output=True)
            (HERE/(name+'.log')).write_text(proc.stdout+proc.stderr)
            row={'a':a,'m':m,'r':r,'p':p,'seed':seed,'file':name,'sha256':hashlib.sha256(data).hexdigest(),
                 'cpp_exit_code':proc.returncode,'cpp_stdout':proc.stdout,'cpp_seconds':round(time.monotonic()-begin,3)}
            assert proc.returncode in (0,2),row
            print(json.dumps(row),flush=True)
            if proc.returncode==0:
                begin=time.monotonic();v=rank_high(a,m,p,pts)
                assert v==a*m*m,(a,m,v)
                row.update(python_rank=v,python_seconds=round(time.monotonic()-begin,3))
                output.append(row);success=True
                print('INDEPENDENT_FULL',a,m,v,flush=True)
                break
            output.append(row)
        assert success,(a,m)
    (HERE/'extra_results.json').write_text(json.dumps(output,indent=2)+'\n')
    print('ALL_4_SMALL_AXIS_DEPENDENCIES_CLOSE_WITH_FRESH_LITERAL_CERTIFICATES',flush=True)

if __name__=='__main__':main()
