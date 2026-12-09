#!/usr/bin/env python3
"""Exact rational replay of the 15/100 envelope proof. No LP solver required."""
from fractions import Fraction as F
from pathlib import Path
import json
from random import Random

B=F(151,1000); L=F(306,1000); EPS=F(1,100000); ETA=F(1,100)

def system(word):
    n=len(word); N=4+2*n
    def U(i): return [F(j==i) for j in range(N)]
    def add(*vs): return [sum(xs,F(0)) for xs in zip(*vs)]
    def neg(v): return [-x for x in v]
    def mul(c,v): return [c*x for x in v]
    def S(vs): return add(*vs) if vs else [F(0)]*N
    h=[U(3+i) for i in range(n)]; d=[U(3+n+i) for i in range(n+1)]
    k=[S(h[:i]) for i in range(n+1)]
    rows={}
    def le(v,c,name):
        assert name not in rows
        rows[name]=(v,F(c))
    p=add(U(0),U(1),U(2)); le(p,1+EPS,'initial mass upper'); le(neg(p),-1,'initial mass lower')
    for i in range(n+1): le(add(d[i],mul(-B,k[i])),B,f'defect {i}')
    for i in range(n):
        x=add(U(0 if word[i]=='q' else 1),S([h[j] for j in range(i) if word[j]==word[i]]))
        v=add(h[i],x,d[i],neg(k[i])); le(v,1+EPS,f'balance upper {i}'); le(neg(v),-1,f'balance lower {i}')
        le(add(k[i],mul(-2,x),neg(d[i]),neg(d[i+1])),-1+EPS,f'cofactor {i}')
        if i+1<n and word[i]!=word[i+1]: le(add(h[i],neg(d[i+2])),0,f'switch {i}')
    return rows,h,d,U(2),add,neg

def cases():
    for n in (1,3,4,5,6):
        rows,*_=system('q'+'r'*n+'q'); yield f'block-length-{n}',rows
    rows,h,d,z,add,neg=system('rqqrrq'); H=add(h[1],h[2]); J=add(h[3],h[4])
    for name,c in [('J-H',add(J,neg(H))),('h4-h1',add(h[4],neg(h[1]))),('H-z-h2',add(H,neg(z),neg(h[2]))),('H-z-h4',add(H,neg(z),neg(h[4]))),('H-d5',add(H,neg(d[5]))),('h4-d5',add(h[4],neg(d[5])))]:
        yield 'margin-'+name,{**rows,'negated margin':(c,ETA)}

def verify():
    data=json.loads(Path(__file__).with_name('certificates.json').read_text())
    seen=set(); terms=columns=0
    for name,rows in cases():
        cert=data[name]; seen.add(name); N=len(next(iter(rows.values()))[0]); v=[F(0)]*N; rhs=F(0)
        for key,m in cert.items():
            assert type(m)==int and m>0 and key in rows
            row,b=rows[key]; v=[a+m*c for a,c in zip(v,row)]; rhs+=m*b; terms+=1
        assert all(x>=0 for x in v) and rhs<0,(name,v,rhs)
        columns+=N; print(name,'nonnegative_columns',N,'rhs',rhs)
    assert seen==set(data)
    print('certificates',len(seen),'weighted_rows',terms,'columns',columns)

def constants():
    assert L>2*B and L-B>F(1,7) and 6*(L-B)<1
    es=[2*B+L,3*B-B*B+(2-B)*L,B+B/(1-B)+2*L]
    assert max(es)<1-F(3,1000)
    assert B/(1-B)<1-L
    assert (1-B)>B/(1-B) # pure-leaf lower versus upper
    assert 3**1000 < 4**849 # 3**(1/(1-B)) < 4
    assert 1-L*(3-B-L)<F(223,1000)<L
    assert 1-B>2*B*(2-L) and 1-B>B*(2-L)**2
    assert (1-3*B+B*B)*(1+L-B)>(1-B)*(1-L)
    assert L-B>0 and 1-B-B*(2-L)>0
    print('rational_constant_checks PASS')

def congruence_checks():
    rng=Random(105220261209); pairs=blocks=cofactor=0
    for _ in range(10000):
        q,r,C=(2*rng.randrange(1,1000)+1 for i in range(3))
        Q=C*q*r; k=max(1,Q.bit_length()-1); d=Q-2**k
        h,j,h2,j2=(rng.randrange(1,16) for i in range(4))
        H,J=2**h,2**j; d1=H*d-C*r; d2=J*d1-C*(H*q-1)
        assert d2==H*J*d-C*(H*q+J*r-1)
        assert (d2-C)%min(H,J)==0; pairs+=1
        if h<=k and d1>0:
            z=d*q-2**(k-h); A=C*r
            assert z>0 and H*z==d+d1*q and z*A==d*d+d1*2**(k-h)
            cofactor+=1
        U,V=2**(h+h2),2**(j+j2); bq,br=2**h2+1,2**j2+1
        DD=C*(U*q-bq)*(V*r-br)-2**(k+h+h2+j+j2)
        assert DD==U*V*d-C*(U*q*br+V*r*bq-bq*br)
        if j+j2>=h+h2 and j2>=h:
            assert (DD-C*(1+2**h2+2**j2))%U==0; blocks+=1
    print('synthetic_two_step',pairs,'positive_cofactor',cofactor,'four_step_congruences',blocks)

if __name__=='__main__':
    verify(); constants(); congruence_checks(); print('PASS')
