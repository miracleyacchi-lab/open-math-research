"""Render sorted, disjoint witness intervals; no claim the list is complete."""
from pathlib import Path
import csv,sys
src=Path(__file__).with_name('pairs37.csv')
out=Path(sys.argv[1])
rows=[]
for x in csv.reader(src.open()):
    rows.append(tuple(int(x[i]) for i in (0,1,4,2,3,5,6,7,9,10,11)))
rows.sort()
assert len(rows)==1356 and sum(y[3]-y[2]+1 for y in rows)==10168
assert all(x[:2]<y[:2] or x[:2]==y[:2] and x[3]<y[2] for x,y in zip(rows,rows[1:]))
assert all((a*b-r)*(hi+1)>r*(a+b-2) for a,b,lo,hi,r,*rest in rows)
nms=[]
for a in range(13,25,2):
    t=[x for x in rows if a<=x[0]<=a+1]
    name='Early37Part'+str(a)
    nms.append(name)
    code='''import Early37Rows
namespace RectangularH3.Middle37.Sample
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

'''
    code+=f'def shard{a} : List Row := [\n  '
    code+=',\n  '.join('⟨'+','.join(map(str,x))+'⟩' for x in t)+']\n'
    code+=f'''
theorem pass{a} : GoodList shard{a}=true := by decide +kernel

theorem count{a} : shard{a}.length={len(t)} ∧
    (shard{a}.map (fun x => x.hi-x.lo+1)).sum={sum(z[3]-z[2]+1 for z in t)} :=
  by decide +kernel

#print axioms pass{a}
#print axioms count{a}
end RectangularH3.Middle37.Sample
'''
    (out/(name+'.lean')).write_text(code)
code=''.join('import '+name+'\n' for name in nms)
code+='''namespace RectangularH3.Middle37.Sample
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def rows := (shard13++shard15) ++ (shard17++shard19) ++ (shard21++shard23)

theorem passed : GoodList rows=true :=
  combine (combine (combine pass13 pass15) (combine pass17 pass19)) (combine pass21 pass23)

theorem counts : rows.length=1356 ∧ (rows.map (fun x => x.hi-x.lo+1)).sum=10168 := by
  simp only [rows,List.length_append,List.map_append,List.sum_append]
  rw [count13.1,count15.1,count17.1,count19.1,count21.1,count23.1,
    count13.2,count15.2,count17.2,count19.2,count21.2,count23.2]
  decide

theorem ribbon_1356 {x : Row} (hx : x∈rows) {t : ℕ} (hl : x.lo≤t) (hu : t≤x.hi) :
    Strict x.a x.b t ∧ expected x.a x.b t=x.r ∧ GridSpan x.a x.b t (expected x.a x.b t) :=
  all_intervals passed hx hl hu

theorem found {a b c : ℕ} (h : rows.any (inRange a b c)=true) :
    GridSpan a b c (expected a b c) := lookup passed h

#print axioms passed
#print axioms counts
#print axioms ribbon_1356
#print axioms found
end RectangularH3.Middle37.Sample
'''
(out/'Early37Table.lean').write_text(code)
(out/'Early37Table.order').write_text(''.join(name+'\n' for name in nms+['Early37Table']))
