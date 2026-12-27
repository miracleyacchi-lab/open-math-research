from pathlib import Path as P
import json,hashlib
d=P(__file__).resolve().parent
def same(f,s):
 if f.exists():assert f.read_bytes()==s
 else:f.write_bytes(s)
data=[]
for da in range(11):
 for db in range(11-da):
  a,b=14+da,55+db;L=a+b-2;r=a*b-L-7
  widths=[]
  # Analytic bound in notes: L<=77, r_min<=r_true<=r_min+1.
  # For each prospective r the two ceil inequalities become a single
  # interval on c, intersected with the genuine seven-by-74 budget.
  for rcur in [r,r+1]:
   E=a*b-rcur
   lo=max(b+1,(rcur-1)*L//(E+1)+1)
   hi=min((a-1)*(b-1)-1,rcur*L//E,67*rcur//74)
   if lo<=hi:
    assert all((a*b*h+L+h-1)//(L+h)==rcur and 7*rcur<=74*(rcur-h) for h in [lo,hi])
    widths.append({'r':rcur,'c_from':lo,'c_to':hi,'cardinality':hi-lo+1})
  if widths:data.append({'a':a,'b':b,'new_a':da,'new_b':db,'required_marks':r,'width_intervals':widths})
differ=sum((t['r']-i['required_marks'])*t['cardinality']for i in data for t in i['width_intervals'])
total=sum(t['cardinality']for i in data for t in i['width_intervals'])
assert len(data)==63 and total==254 and differ==1
out={'status':'ARITHMETIC RESEARCH, NOT accepted; no genuine raw 518 or new official H3 cut claimed. Every interval would follow from the identical original #133 witness, if its selected 74 owners and all raw equations are verified and the two-axis transport and its cardinality conversion are checked. No additions to known nonhit count.','parentSparseInput':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39','conditions':'a=14+da,b=55+db,L=a+b-2,r0=ab-L-7. min<=r=ceil(abc/(L+c)), 74c<=67r. Both original selected pivots x0,y0 nonzero.','proof_of_bounded_truncation':'At the true rank E=ab-r<=L+7, 74(r-1)L <74c(E+1)<=67r(E+1). Therefore 7rL<536r+74L. If L>=78, then (7L-536)r>=696(7L-536)>=74L. If r>=r0+2 then E<=L+5: 7rL<402r+74L impossible when L>=67,r>=696. Thus da+db<=10 and r=r0 or r0+1. No scanning third widths. Actual first mark count r0=696+(b0-1)da+(a0+da-1)db.','pairs':len(data),'widths':total,'at_initial_rank':total-differ,'at_next_rank':differ,'rows':data}
raw=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode()
same(d/'true_native_axis_padding_63_boxes_254_conditional_widths.json',raw)
print(len(data),total,len(raw),hashlib.sha256(raw).hexdigest())
