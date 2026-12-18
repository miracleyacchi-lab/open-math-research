import hashlib,json,re,sys
from pathlib import Path
raw,sg=map(lambda p:Path(p).read_bytes(),sys.argv[1:])
assert hashlib.sha256(raw).hexdigest()=="ae0ac3b4301b2314344471891956bc5d08fa18719d1b9709a7a462250ba0ec2f"
d=json.loads(raw)
g=2
bs=list(map(int,re.search(r'^\|\s*⟨2,_⟩\s*=>\s*#\[([0-9,]+)\]',sg.decode(),re.M)[1].split(',')))
assert len(bs)==38
ax=[bs[j//16]//64**(j%16)%64 for j in range(593)]
rr=d['receivers'][g]
m=d['owner_counts']
own=[i for i,n in enumerate(m) for _ in range(n)]
st=[sum(m[:i]) for i in range(15)]
out=[]
for s,x in enumerate(rr['slots']):
 ts=x['tickets']
 if not any(t['combination'] is not None for t in ts):continue
 assert sum(t['combination'] is not None for t in ts)==1
 rows=[dict(kind='completion',mid=j,third=j) for j in x['completion']]
 runs=[(x['completion'][0],len(x['completion']),True)]
 assert list(range(runs[0][0],runs[0][0]+runs[0][1]))==x['completion']
 for tn,t in enumerate(ts):
  ev=t['eval'];o=t['owner'];k,q,mask=d['data'][o];D=d['degree'][o];a=st[o];v=ev-a
  assert own[ev]==o
  rows.append(dict(kind='ordinary',mid=ev,third=ev,ticket=tn))
  for j in t['pure']:
   u=j-a
   assert own[j]==o and u!=v
   if k<=v<k+q:
    assert k<=u<v and (o+2+((mask>>u)&1))%15==g
   else:
    lo,hi=(0,k) if v<k else (k+q,m[o])
    assert u in [j for j in range(lo,hi) if j!=v][:D]
    assert (o+2+(min(u,v)<k+q and ((mask>>min(u,v))&1)))%15==g
   rows.append(dict(kind='pure',mid=j,third=ev,ticket=tn))
  c=t['combination']
  dim=0
  if c is not None:
   assert k<=v<k+q and (o+2+((mask>>v)&1))%15==g
   assert c['core']==list(range(a,a+k)) and c['earlier']==list(range(a+k,ev))
   assert t['pure']==[a+u for u in range(k,v) if (o+2+((mask>>u)&1))%15==g]
   dim=c['dimension']
   assert dim==D-v+k>0
   rows.extend(dict(kind='combination',mid=None,third=ev,ticket=tn,combination_index=i) for i in range(dim))
  runs.append((ev,1+len(t['pure'])+dim,False))
 assert len(rows)==27
 marks={r['third'] for r in rows}
 assert all(own[j] not in (1,2) for j in marks) and marks=={j for j in range(593) if ax[j]==s}
 out.append(dict(seat=s,rows=rows,runs=runs,tickets=ts))
assert [x['seat'] for x in out]==[12,13,14,15,16,17,19,20,21,22,23,32]
ls=Path('/tmp/h3-split-r2-unit-third169/SplitReceiver2CompactThird169.lean').read_text()
prefix=ls[ls.index('namespace '):ls.index('/-- Receiver 2 only')]
literal="def r2NestedSlots (s : Fin 12) : Fin 39 :=\n  ⟨( #["+ ",".join(str(x['seat']) for x in out) +"] : Array ℕ)[s.val]! % 39, Nat.mod_lt _ (by decide)⟩\n\n"
literal+='def r2NestedThirdReceipt (s : Fin 12) : List ℕ := match s.val with\n'
literal+=''.join(f"  | {i} => ["+','.join(str(r['third']) for r in x['rows'])+"]\n" for i,x in enumerate(out))
literal+='  | _ => []\n\n'
src='import SplitReceiver2CompactThird169\n\n'+prefix+literal
src+='def r2NestedSections : Fin 12 → List ThirdRun\n'
src+=''.join(f"  | {i} => ["+','.join(f"⟨{a},{n},{str(f).lower()}⟩" for a,n,f in x['runs'])+"]\n" for i,x in enumerate(out))
src+='  | _ => []\n\n'
bridge=ls[ls.index('def r2CompactThird'):ls.index('/-- Exact literal third factor')]
for a,b in [('r2CompactThird','r2NestedThirdRuns'),('r2_third','r2_nested_third'),('r2_unit_third','r2_nested_third'),('r2CompactSections','r2NestedSections'),('r2UnitSlots','r2NestedSlots'),('r2ThirdReceipt','r2NestedThirdReceipt'),('unit2Third','r2NestedThird'),('Fin 27) 27 27','Fin 27) 12 27'),('(2:Fin 15) 27 27','(2:Fin 15) 12 27'),('(s j : Fin 27)','(s : Fin 12) (j : Fin 27)'),('(s : Fin 27)','(s : Fin 12)')]:
 bridge=bridge.replace(a,b)
# The data are in receipt order: completion, then each ticket's ordinary,
# pure and survivor coordinates.
src+=bridge+'''/-- Unit and nested families coexist on the same third chart. The nested
matrix columns here are in receipt order (completion, then each ticket's
ordinary, pure and survivor columns), not a future middle matrix order. -/
theorem r2_full_third_with_units_and_nested (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 2)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 2,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 2 t.val)) ∧
      (∀ (s j : Fin 27),
        vecMul (fun l => p (unit2Third s j,l)) G=axis (r2UnitSlots s)) ∧
      ∀ (s : Fin 12) (j : Fin 27),
        vecMul (fun l => p (r2NestedThird s j,l)) G=axis (r2NestedSlots s) := by
  obtain ⟨p,hp,hfull,hunit⟩ := r2_full_third_with_units E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 2))).map (eval p)
  refine ⟨p,hp,hfull,?_,r2_nested_third_of_full z G hfull⟩
  intro s j
  simpa only [r2UnitThirdRow,rawPoly,eval_X] using hunit s j

#print axioms r2_nested_third_mark_receipt
#print axioms r2_nested_third_of_full
#print axioms r2_full_third_with_units_and_nested
end
end RectangularH3.SmallWide.Split169
'''
Path('SplitReceiver2NestedThird170.lean').write_text(src)
from collections import Counter
C=Counter(r['kind'] for x in out for r in x['rows'])
C.update(seats=len(out),rows=sum(len(x['rows']) for x in out),raw=sum(sum(n if flag else 1 for _,n,flag in x['runs']) for x in out))
Path('Receipt.json').write_text(json.dumps({'receipt':hashlib.sha256(raw).hexdigest(),'segments':hashlib.sha256(sg).hexdigest(),'counts':C,'seats':out},indent=2)+'\n')
print(C)
