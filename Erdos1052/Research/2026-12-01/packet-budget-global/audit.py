from fractions import Fraction as Q
from functools import lru_cache
import json

SPECS = [
    ('sf_neg', Q(59,75), Q(48,59), 27, (), False),
    ('sf_pos', Q(959,780), Q(5,4), 32, (1,), False),
    ('ns_neg', Q(63,64), Q(1), 31, (0,), False),
    ('ns_pos', Q(1), Q(64,63), 28, (), True),
]
B = Q(627,625)
T = Q(3,2)

def rows():
    out = []
    for name, lo, hi, cutoff, exempt, strict in SPECS:
        for w in range(cutoff):
            if w in exempt: continue
            n = Q(5**w)
            while n/2 >= lo and not (strict and n/2==lo): n /= 2
            while n < lo or (strict and n==lo): n *= 2
            direct = [Q(5**w)*Q(2)**h for h in range(-3*w-10, 3)
                      if (Q(5**w)*Q(2)**h > lo if strict else Q(5**w)*Q(2)**h >= lo)
                      and Q(5**w)*Q(2)**h < T*hi]
            assert direct == ([n] if n<T*hi else []), (name,w,direct,n)
            if n >= T*hi: continue
            saving = cutoff-w
            ratio = n/hi
            assert ratio >= B**saving
            out.append((name,w,saving,ratio))
    return out

def main():
    r = rows()
    cap = 0
    while B**(cap+1)<T: cap+=1
    assert cap==126 and B**127>T
    # Exact unbounded knapsack: min product among all multisets of a given total saving.
    best=[None]*(cap+1); best[0]=Q(1)
    for j in range(1,cap+1):
        opts=[best[j-s]*f for _,_,s,f in r if s<=j and best[j-s] is not None]
        if opts: best[j]=min(opts)
    # Independent method: unbounded item-by-item updates, ascending saving.
    alt=[None]*(cap+1); alt[0]=Q(1)
    for _,_,s,f in r:
        for j in range(s,cap+1):
            if alt[j-s] is not None:
                candidate=alt[j-s]*f
                if alt[j] is None or candidate<alt[j]: alt[j]=candidate
    assert best==alt
    sharp=max(j for j,x in enumerate(best) if x is not None and x<T)
    assert sharp==123
    @lru_cache(None)
    def group(name,n):
        # At most n ordinary low-cost packets; W=0 sf_neg handled separately.
        dp=[None]*(sharp+1); dp[0]=Q(1)
        choices=[(s,f) for t,w,s,f in r if t==name and not (t=='sf_neg' and w==0)]
        for _ in range(n):
            nxt=dp[:]
            for j,v in enumerate(dp):
                if v is None: continue
                for s,f in choices:
                    if j+s<=sharp and (nxt[j+s] is None or v*f<nxt[j+s]):
                        nxt[j+s]=v*f
            if nxt==dp: break
            dp=nxt
        return dp
    bounded=[]
    for k in range(2,11):
        N=2**(k-1); C=2*k-3
        neg=group('sf_neg',min(N,sharp))[:]
        neg0=group('sf_neg',min(N-1,sharp)); f0=Q(59,48)
        for j,v in enumerate(neg0):
            if v is not None and j+27<=sharp:
                f=v*f0
                if neg[j+27] is None or f<neg[j+27]: neg[j+27]=f
        pos=group('sf_pos',min(N-1-C,sharp))
        saving=max(i+j for i,x in enumerate(neg) for j,y in enumerate(pos)
                   if x is not None and y is not None and i+j<=sharp and x*y<T)
        lower=59*N-31-31*C-saving
        assert lower>=59*N-62*k-61
        bounded.append(dict(k=k,negative_packets=N,positive_nontrivial_packets=N-1,
                            max_one_budget_positive=C,relaxed_saving=saving,lower=lower))
    assert [x['lower'] for x in bounded]==[5,58,226,618,1479,3281,6995,14485,29527]
    result={'rows':[dict(group=t,w=w,saving=s,lower=str(f)) for t,w,s,f in r],
            'uniform_cap':cap,'relaxed_exact_cap':sharp,'bounded_squarefree_packet_counts':bounded,
            'boundary':[dict(saving=j,minimum=str(best[j])) for j in range(123,127)],
            'squarefree_bounds':[dict(k=k,old=2**(k+1)-2*k,
                new=max(2**(k+1)-2*k,59*2**(k-1)-62*k-61)) for k in range(2,11)]}
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=='__main__': main()
