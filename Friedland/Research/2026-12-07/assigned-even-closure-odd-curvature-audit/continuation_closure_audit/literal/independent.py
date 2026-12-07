#!/usr/bin/env python3
"""Independent literal high-pivot exact rank check of successful certificates.
Uses Python integer bit planes, not C++ low-pivot word elimination.
"""
from pathlib import Path
from scan import rank
import json
MASK=(1<<64)-1

def gen(seed,p):
 while True:
  seed=(seed+0x9e3779b97f4a7c15)&MASK
  z=seed;z=((z^(z>>30))*0xbf58476d1ce4e5b9)&MASK;z=((z^(z>>27))*0x94d049bb133111eb)&MASK
  yield (z^(z>>31))%p

def columns(a,m,p,seed):
 rng=gen(seed,p);r=rank(a//2,m)
 for _ in range(r):
  x=[next(rng) for _ in range(a)];y=[next(rng) for _ in range(m)];z=[next(rng) for _ in range(m)]
  yz=[(j*m+k,y[j]*z[k]%p) for j in range(m) for k in range(m) if y[j]*z[k]%p]
  xz=[(i*m*m+k,x[i]*z[k]%p) for i in range(a) for k in range(m) if x[i]*z[k]%p]
  xy=[((i*m+j)*m,x[i]*y[j]%p) for i in range(a) for j in range(m) if x[i]*y[j]%p]
  for count,shift,prod in ((a,m*m,yz),(m,m,xz),(m,1,xy)):
   for q in range(count):
    one=sum(1<<(i+q*shift) for i,v in prod if v==1)
    two=sum(1<<(i+q*shift) for i,v in prod if v==2)
    yield one,two

def exact(a,m,p,seed):
 n=a*m*m;b={}
 for one,two in columns(a,m,p,seed):
  if p==2:
   assert not two
   while one:
    pivot=one.bit_length()-1
    if pivot not in b:b[pivot]=one;break
    one^=b[pivot]
  else:
   while one|two:
    pivot=(one|two).bit_length()-1;positive=(one>>pivot)&1
    if pivot not in b:
     b[pivot]=(one,two) if positive else (two,one);break
    c,d=b[pivot]
    if positive:c,d=d,c
    zz=~(one|two);ww=~(c|d)
    one,two=(one&ww)|(zz&c)|(two&d),(two&ww)|(zz&d)|(one&c)
  if len(b)==n:return n
 return len(b)

def certs(path):
 for line in Path(path).read_text().splitlines():
  a,m,p,seed=map(int,line.split()[:4]);v,n=map(int,line.split()[4].split('/'))
  if v==n:yield a,m,p,seed

if __name__=='__main__':
 target={(a,m) for a,m,r in json.loads(Path('uncovered.json').read_text())}
 C=list(certs('literal.log'))
 assert {(a,m) for a,m,p,seed in C}==target and len(C)==len(target)==13
 C+=list(certs('small_literal2.log'))
 for a,m,p,seed in C:
  v=exact(a,m,p,seed);assert v==a*m*m,(a,m,p,seed,v)
  print(a,m,p,seed,v,flush=True)
 print('ALL independent literal checks',len(C),'PASS')
