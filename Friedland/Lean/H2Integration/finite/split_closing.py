"""Bound the two large final row comparisons independently of the witness width.
The SeedRecord and all arithmetic inputs stay unchanged.
"""
from fin_intervals import certify

def split_closing(src,c,capacity=4096,*,by_template=False):
    if capacity<1:raise ValueError(capacity)
    key=str(c['a'])+'_'+str(c['m'])
    a,n,r,u,h=[c[k] for k in ('a','templates','d','N','h')]
    target='  · decide +kernel\n  · decide +kernel\n  · intro t i\n'
    if src.count(target)!=1 or src.count('theorem complete :')!=1:
        raise ValueError('Expected the two SeedRecord row checks for '+key)
    # Sum of m across labels is a*h*h-u. The two predicates together
    # check a*h*h terms for each (template, row) pair.
    cap=max(1,capacity//(n*a*h*h))
    pivot=f'''∀ (t:Fin {n}) (l:Fin {a}) (x:Fin (m l)),
    entry ((dS t)[i.val]?.getD 0) (crCode (l,(dC l x).2)).val =
      entry ((blocka t l)[i.val]?.getD 0) x.val'''
    residual=f'''∀ (t:Fin {n}) (z:Fin {u}), let l:=(idx z).1
    (entry ((W{key}.R t)[i.val]?.getD 0) z.val +
       entry ((blocky t l)[i.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((dS t)[i.val]?.getD 0) (crCode (l,dU l (idx z).2)).val'''
    if n*(a*h*h-u)>capacity:
        raise ValueError('A pivot row exceeds the comparison limit '+key)
    data=certify('matchPivot',r,pivot,cap)
    if n*u>capacity or by_template:
        # Change the outer index only. In particular, 13_258 has 4136
        # residual entries per row but only 1128 per template.
        if r*u>capacity:raise ValueError('A residual template exceeds the comparison limit '+key)
        by_t=f'''∀ (j:Fin {r}) (z:Fin {u}), let l:=(idx z).1
    (entry ((W{key}.R i)[j.val]?.getD 0) z.val +
       entry ((blocky i l)[j.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((dS i)[j.val]?.getD 0) (crCode (l,dU l (idx z).2)).val'''
        data+=certify('matchTemplate',n,by_t,capacity//max(1,r*u))
        rule='matchTemplate t l z'
    else:
        data+=certify('matchResidual',r,residual,cap)
        rule='matchResidual l t z'
    proofs=f'''  · exact fun t i l x => matchPivot l t i x
  · exact fun t l z => {rule}
  · intro t i
'''
    return 'import FinIntervals\n'+src.replace(target,proofs).replace('theorem complete :',data+'\ntheorem complete :')
