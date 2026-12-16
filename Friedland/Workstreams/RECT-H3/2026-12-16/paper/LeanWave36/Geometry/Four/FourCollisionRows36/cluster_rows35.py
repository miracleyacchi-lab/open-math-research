from pathlib import Path
import sys
def cons(rhs,hname):
 return '(Bool.and_eq_true_iff.mpr ⟨'+rhs+','+hname+'⟩)'
def make(name,a,b,c,r,m,batch=8):
 ns='RectangularH3.Binary.Cluster.'+name
 header=f"""namespace {ns}
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192
"""
 row=f'localRow data {a} {b} {c} {r} {m}'
 parts=[]
 for i in range(a):
  for j in range(0,b,batch):
   mod=name+f'P{i}_{j}'
   s=f"import {name}"+("Test" if i+j==0 else "Data")+"\n"+header
   for v in range(j,min(j+batch,b)):
    if i+v:
     s+=f"theorem row{i}_{v} : {row} {i} {v}=true := by rfl\n"
   s+=f"#print axioms row{i}_{min(j+batch,b)-1}\nend {ns}\n"
   Path(mod+'.lean').write_text(s);parts.append(mod)
 agg=''.join(f'import {q}\n' for q in parts)+header
 for i in range(a):
  rhs=f'(rfl : checkRange ({row} {i}) 0=true)'
  for j in range(b):rhs=cons(rhs,f'row{i}_{j}')
  agg+=f"theorem plane{i} : checkRange ({row} {i}) {b}=true :=\n  {rhs}\n"
 rhs=f'(rfl : checkRange (fun i => checkRange ({row} i) {b}) 0=true)'
 for i in range(a):rhs=cons(rhs,f'plane{i}')
 agg+=f'''
theorem all_rows : checkRange (fun i => checkRange ({row} i) {b}) {a}=true :=
  {rhs}

theorem valid_cross : valid data {a} {b} {c} {r} {m}=true := by
  rw [valid,Bool.and_eq_true]
  constructor
  · rw [←link_eq];exact link
  · have h := all_rows
    simp only [local_eq] at h
    exact h

#print axioms all_rows
#print axioms valid_cross
end {ns}
'''
 Path(name+'Pack.lean').write_text(agg)
 parts.append(name+'Pack')
 Path(name+'.parts').write_text(' '.join(parts)+'\n')
if __name__=='__main__':make('Crossed4_24_32',4,24,32,53,138)
