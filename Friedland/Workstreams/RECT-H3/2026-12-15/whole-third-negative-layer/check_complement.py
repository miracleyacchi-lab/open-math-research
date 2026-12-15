"""Exact enumeration of failure of the stated analytic gates."""
from pathlib import Path
import json

def formats(a,limit):
    for b in range(a,limit+1):
        L=a+b-2
        E=2*L+3
        r=a*b-E
        for c in range(max(b+1,((r-1)*L)//(E+1)+1),
                       min((a-1)*(b-1)-1,r*L//E)+1):
            K=r-2*c
            sigma=K*L-3*c
            assert (a*b*c+L+c-1)//(L+c)==r and K>0 and 0<=sigma<L+c
            P=c-K
            k=(P+K-1)//K
            yield b,c,L,K,P,k,sigma

def complement():
    out=[]
    out.extend((5,b,c) for b,c,L,K,P,k,sigma in formats(5,64)
               if not(b>=14 and 3*k<=b-1))
    out.extend((6,b,c) for b,c,L,K,P,k,sigma in formats(6,44)
               if not(L>=22 and 3*k<=L-3))
    for a in range(7,14):
        n=a-2
        B=((3*n-1)//2)*(2*n+3)+6*n+9
        for b,c,L,K,P,k,sigma in formats(a,B):
            if (b>=8 and L>=14 and P>=2*K and c<=K*(L//3)
                and (a-3)*(b-3)>=2*k+3 and (a-2)*(b-5)>=2*k):
                continue
            v=L%3
            h=(L-3-v)//3
            if (v and sigma<K*v and b>=9 and L>=20 and h>=5
                and (a-3)*(b-3)>=4*(h+1)+5
                and P>=(6*h+8 if v==1 else 4*h+10)):
                continue
            out.append((a,b,c))
    return out

def main():
    results=[json.loads(s) for s in Path(__file__).with_name('full_gf4.log').read_text().splitlines()]
    cases=complement()
    assert cases==[tuple(x[key] for key in ('a','b','c')) for x in results]
    assert len(cases)==27 and all(x['normal_array_rank']==x['normal_cols'] for x in results)
    print(json.dumps(dict(complement=cases,formats=len(cases),
          tangent_rank_sum=sum(a*b*c for a,b,c in cases),
          gale_rank_sum=sum(x['normal_array_rank'] for x in results))))

if __name__=='__main__':main()
