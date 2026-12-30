"""Audit log coverage, close the odd parts and multiply out every hit. Python 3.10+."""
from pathlib import Path
import sys
from math import prod
from cofactor import fac, solve, prior_bases

if not __debug__:
    raise RuntimeError('Assertions required')
known={6,60,90,87360,146361946186458562560000}
expected_open={(3,8,11),(3,9,13)}

def shard(i,mode,verbose=False):
    assert 0<=i<6
    assert mode in ("test","gap")
    rows=[]
    for L in range(1+2*i,512,12):
        if mode=='gap' and L in (243,405):
            states,cover=prior_bases(L)
            if verbose:print("prefix cover",L,states,len(cover))
            rows.extend((L,*m) for m in cover)
        else:
            rows.append((L,*fac(L)))
    return rows

def labels(T):
    factors=[fac(t) for t in T]
    assert all(len(f)==1 for f in factors)
    bases={next(iter(f)) for f in factors}
    assert len(bases)==len(T)
    return bases

def one(name,parts,start):
    lines=[];counts=[];prefix={};cases=[]
    for i in range(parts):
        data=Path(f'{name}{i}.log').read_text().splitlines()
        assert data.pop()==f'complete {i} {parts}'
        for s in data:
            op,*v=s.split()
            v=list(map(int,v))
            if op=='batch':
                m,size,batch,n,peak,num=v
                assert (m==1 and i==0) or (start<=m<=40 and m%parts==i)
                lines.append(m)
                counts.append((m,size,batch,n,num))
            elif op=='row':
                p,x,e,*A=v
                assert (i==0 and m==1) or m==8
                assert fac(p)=={p:1} and e>=max(x,2) and 1<=x<=10
                M=tuple(sorted(A+[p**e]))
                assert p in labels(M)
                assert prod(t+1 for t in M)*p**x==prod(M)<<(p**x).bit_length()
                cases.append((p,x,e,M))
            else:
                assert op=='prefix' and i==0
                m,size=v
                assert m not in prefix
                prefix[m]=size
    assert sorted(lines)==[1,*range(start,41)] and sorted(prefix)==list(range(4,41))
    assert prefix[40]==0
    assert all(m<=8 or (size==prefix[m] and num==0) for m,size,batch,n,num in counts)
    assert len(cases)==len(set(cases))==sum(t[4] for t in counts)==(23 if name=="one" else 22)
    cases.sort()
    print(name,'projection',sum(t[2] for t in counts),'inputs',sum(t[3] for t in counts),'states',len(cases),'rows')
    extra=[(p**x,*M) for p,x,e,M in cases if p**x>511 and (p,x,e) not in expected_open]
    assert {(p,x,e) for p,x,e,M in cases if e>10}==expected_open
    if name=='one':assert len(extra)==9 and Path('extra.in').read_text()==''.join(' '.join(map(str,t))+'\n' for t in extra)
    return extra,cases

def parse(path,rows):
    data=Path(path).read_text().splitlines()
    assert data.pop()==f'complete {len(rows)}'
    k=nodes=alive=depth=seen=0
    out=[]
    for s in data:
        u,v=s.split(' | ')
        cmd,*keys=u.split()
        assert tuple(map(int,keys))==rows[k]
        L=rows[k][0]
        if cmd=='hit':
            a,*B=map(int,v.split())
            assert a>=1 and B==sorted(B)
            assert not labels(B).intersection(fac(L))
            d=L.bit_length()-1 if L>1 else -1
            assert (2**a+1)*prod(q+1 for q in B)==L*prod(B)<<(a-d)
            out.append((L,a,tuple(B)))
            seen+=1
        else:
            assert cmd=='done'
            n,b,m,y=map(int,v.split())
            assert seen==y and n>=1 and n>=b and m<=92
            nodes+=n
            alive+=b
            depth=max(depth,m)
            k+=1
            seen=0
    assert k==len(rows) and seen==0 and len(out)==len(set(out))
    return nodes,alive,depth,out

def read(mode,extra):
    results=[parse(f'{mode}{i}.log',shard(i,mode,True)) for i in range(6)]
    hits={v for n,b,m,out in results for v in out}
    print(mode,'L<=511',sum(t[0] for t in results),'states',sum(t[1] for t in results),
          'expanded',max(t[2] for t in results),'depth',len(hits),'hits')
    n,b,m,out=parse(mode+'-extra.log',extra)
    print(mode,'extra',n,'states',b,'expanded',m,'depth',len(out),'hits')
    assert not out
    return hits

def finish(hits):
    answers=set();total=0
    for L,a,B in sorted(hits):
        nstates,span,choices=(0,0,[()]) if L==1 else solve(L,labels(B))
        print('cofactor',L,a,*B,'|',nstates,span,len(choices))
        total+=nstates
        for A in choices:
            whole=B+A
            labels(whole)
            n=(1<<a)*prod(whole)
            assert (2**a+1)*prod(q+1 for q in whole)==2*n
            K=a+sum(next(iter(fac(q).values())) for q in whole)-2*(1+len(whole))+3
            print('solution',n,'K',K,'a',a,'L',L,'B',B,'A',A)
            assert K<=11
            answers.add(n)
    print('cofactor total',total)
    assert answers==known
    print('complete',*sorted(answers))

if __name__=='__main__':
    if len(sys.argv)>1:
        for row in shard(int(sys.argv[1]),sys.argv[2]):print(*row)
    else:
        extra,cases=one('one',4,9)
        _,other=one('ao',3,8)
        assert [v for v in cases if v[0]!=271]==other
        assert [v[0] for v in cases if v[0]==271]==[271]
        primary=read('gap',extra)
        second=read('test',extra)
        assert (13,10,(3,7,25,41)) in primary
        assert (49,10,(3,13,25,41)) in primary
        assert (129,8,(257,)) in primary
        assert primary==second
        finish(primary)
