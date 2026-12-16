"""Generate literal mixed-scale proof rows. Arithmetic search is not proof."""
from dual37 import chart
from pathlib import Path
import sys,csv
src=Path(__file__).with_name('dual37.csv')
out=Path(sys.argv[1])
def route(a,b,r,Q,P,t):
    if t not in ('S','ST'): return '.simple'
    if t=='ST': a,b=b,a
    plan=chart(a,Q,P)
    assert plan, (a,Q,P)
    W,q,p,tq,e,g,m,n,u,v,k=plan
    assert q*tq==Q and p*tq==P and Q+m*g==P
    assert min(q,tq,e,g,n)>0 and a==e*g+2+q*k and m*n<=Q and (not v or m*(n+1)<=Q)
    assert Q+e*g<=(e*g+1)*(e*n)+m*n and u*(Q-m*n)+v*(Q-m*(n+1))==P and W==u*(e*n)+v*(e*(n+1))
    assert not k or (q<=W and p<=q*(e*g+2) and q+p<=W*q)
    assert (q<=a or p-q+2<=a) and q<=p and q<=q*a-p and W<=b and (q*a-p)*b<=p*(a-2)+q*r
    return ('.direct' if t=='S' else '.flipped')+' ⟨'+','.join(map(str,plan))+'⟩'
rows=[]
for x in csv.reader(src.open()):
    a,b,lo,hi,r,q,p,n,u,v,m=(int(x[i]) for i in (0,1,4,2,3,5,6,7,9,10,11))
    rows.append((a,b,lo,hi,r,q,p,n,u,v,m,route(a,b,r,q,p,x[8]),route(a,b,r,u,v,x[12])))
rows.sort()
assert len(rows)==4699 and sum(y[3]-y[2]+1 for y in rows)==22323
assert all(x[:2]<y[:2] or x[:2]==y[:2] and x[3]<y[2] for x,y in zip(rows,rows[1:]))
assert all((a*b-r)*(hi+1)>r*(a+b-2) for a,b,lo,hi,r,*rest in rows)
order=[]
def record(t):
    return '⟨'+','.join(map(str,t))+'⟩'
ids=[]
for a in range(13,25):
    u=[x for x in rows if x[0]==a]
    for i in [0,1]:
        t=u[i*len(u)//2:(i+1)*len(u)//2]
        key=f'{a}{i}'
        ids.append(key)
        name='Early37DualPart'+key
        order.append(name)
        code='''import Early37DualRows
namespace RectangularH3.Middle37.Dual
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

'''
        code+=f'def shard{key} : List Row := [\n  '
        code+=',\n  '.join(record(x) for x in t)+']\n'
        code+=f'''
theorem pass{key} : GoodList shard{key}=true := by decide +kernel

theorem count{key} : shard{key}.length={len(t)} ∧
    (shard{key}.map (fun x => x.hi-x.lo+1)).sum={sum(z[3]-z[2]+1 for z in t)} :=
  by decide +kernel

#print axioms pass{key}
#print axioms count{key}
end RectangularH3.Middle37.Dual
'''
        (out/(name+'.lean')).write_text(code)
def joined(ids,typ):
    if len(ids)==1:return ('shard' if typ==0 else 'pass')+ids[0]
    mid=len(ids)//2
    x=joined(ids[:mid],typ);y=joined(ids[mid:],typ)
    return f'({x} ++ {y})' if typ==0 else f'(combine {x} {y})'
def tally(ids):
    return ',\n    '.join(','.join(f'count{k}.{i}' for k in ids[j:j+4]) for i in [1,2] for j in range(0,len(ids),4))
code=''.join('import '+name+'\n' for name in order)
code+='''namespace RectangularH3.Middle37.Dual
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

'''
code+=f'def rows := {joined(ids,0)}\n\n'
code+=f'theorem passed : GoodList rows=true :=\n  {joined(ids,1)}\n\n'
code+='''theorem counts : rows.length=4699 ∧ (rows.map (fun x => x.hi-x.lo+1)).sum=22323 := by
  simp only [rows,List.length_append,List.map_append,List.sum_append]
  rw ['''+tally(ids)+''']
  decide

theorem scaled_4699 {x : Row} (hx : x∈rows) {t : ℕ} (hl : x.lo≤t) (hu : t≤x.hi) :
    Strict x.a x.b t ∧ expected x.a x.b t=x.r ∧ GridSpan x.a x.b t (expected x.a x.b t) :=
  all_intervals passed hx hl hu

theorem found {a b c : ℕ} (h : rows.any (inRange a b c)=true) :
    GridSpan a b c (expected a b c) := lookup passed h

#print axioms passed
#print axioms counts
#print axioms scaled_4699
#print axioms found
end RectangularH3.Middle37.Dual
'''
(out/'Early37DualTable.lean').write_text(code)
(out/'Early37DualTable.order').write_text(''.join(n+'\n' for n in order+['Early37DualTable']))
