#!/usr/bin/env python3
"""Arithmetic-only catalog audit: no matrices and no Lean proof claims."""
import collections,json,sys
from paired_roster_catalog155 import read_pin, receipts

def load_audit_banks(path):
    src=open(path).read()
    return compile(src[src.index('def make('):src.index('\nrows=[]')],path,'exec')

def audit(T, code, split_receipt):
    a,b,c,r=(T[x] for x in ('a','b','c','rank'))
    M=T['owner_counts']
    A=[sum(M[:i]) for i in range(a)]
    assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    owner={A[i]+j:i for i in range(a) for j in range(M[i])}
    d=dict(D=T,a=a,b=b,r=r,M=M,A=A,owner=owner)
    exec(code,d)
    make=d['make']
    assert all(m<=b and c>=m+M[i-1] for i,m in enumerate(M))
    k,q,mask=zip(*T['data'])
    cap=[M[i]+M[(i+1)%a]-b for i in range(a)]
    assert all(0<=cap[i]<k[i] and k[i]+q[i]<=M[i] and
               q[i]<=cap[i] for i in range(a))
    assert all(b-m<=min(M) for m in M)
    hist=collections.Counter(); bank=[]; multi=[]; gaps=collections.Counter()
    for g,G in enumerate(T['receivers']):
        w=b-M[g]; n=c-M[g]-M[g-1]
        assert G['K']==w and len(G['slots'])==n
        seen={}
        for j,s in enumerate(G['slots']):
            nest=[t for t in s['tickets'] if t['combination'] is not None]
            hist[len(nest)]+=1
            if len(nest)==1:
                try: bank.append(dict(slot=j,**make(g,s,nest[0])))
                except AssertionError: gaps['bank_shape']+=1
            if len(nest)>1: multi.append((g,j,len(nest)))
            for t in nest:
                o=t['owner']; index=t['eval']-A[o]-k[o]
                bank_cols=t['combination']['dimension']
                assert 0<=index<q[o]<=cap[o]<=k[o], (a,b,c,g,j,o)
                assert bank_cols==cap[o]-index
                assert (o+T['offset']+((mask[o]>>(k[o]+index))&1))%a==g
            cols=[(m,m) for m in s['completion']]
            for t in s['tickets']:
                e,o=t['eval'],t['owner']; assert owner[e]==o
                cols.append((e,e))
                for m in t['pure']:
                    x,y=m-A[o],e-A[o]
                    assert owner[m]==o
                    pigment=lambda j:(o+T['offset']+((mask[o]>>j)&1))%a
                    core=0<=x<k[o] and 0<=y<k[o] and x!=y and x-(y<x)<cap[o] and pigment(min(x,y))==g
                    tail=k[o]<=x<y<k[o]+q[o] and pigment(x)==g
                    base=k[o]+q[o]
                    terminal=(base<=x<M[o] and base<=y<M[o] and x!=y and
                        x-base-(y<x)<cap[o] and cap[o]<M[o]-base and
                        (o+T['offset'])%a==g)
                    if not (core or tail):
                        gaps['terminal_pure' if terminal else 'other_pure']+=1
                    cols.append((m,e))
                if t['combination']:
                    cols.extend((None,e) for _ in range(t['combination']['dimension']))
            assert len(cols)==w
            for _,e in cols:
                assert owner[e] not in (g,(g-1)%a) and seen.get(e,j)==j
                seen[e]=j
    if not multi and not gaps['bank_shape']:
        for g in range(a): split_receipt(T,bank,g)
    return dict(format=[a,b,c,r], seats=dict(hist), gaps={k:v for k,v in gaps.items() if v}, multi=multi)
if __name__=='__main__':
    script,cases,ns=read_pin(sys.argv[1])
    code=load_audit_banks(str(__import__('pathlib').Path(__file__).with_name('audit_banks.py')))
    from batch_inputs import split_receipt
    for a,b,t in cases:
        T=receipts(script,a,b,t,ns)
        print(json.dumps(audit(T,code,split_receipt),sort_keys=True),flush=True)
