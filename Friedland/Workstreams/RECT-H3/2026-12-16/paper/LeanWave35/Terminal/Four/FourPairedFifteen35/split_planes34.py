from pathlib import Path
import sys
b,c,i=map(int,sys.argv[1:]);a=4;r=(a*b*c+a+b+c-3)//(a+b+c-2)
name=f'Paired4_{b}_{c}';ns=f'RectangularH3.Ternary.{name}'
part=Path(f'{name}Plane{i}.lean')
s=f'''import {name}Data
namespace {ns}
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

def row{i} (j : Nat) := checkRange (fun k =>
    accum (block D 4 {b} {c} {i} j k) {r} == (2^(slot {b} {c} {i} j k), 0)) {c}
'''
rhs='(rfl : checkRange row'+str(i)+' 0=true)'
for j in range(b):
 s+=f'theorem row{i}_{j} : row{i} {j}=true := by rfl\n'
 rhs='(Bool.and_eq_true_iff.mpr ⟨'+rhs+f',row{i}_{j}⟩)'
s+=f'''
theorem plane{i} : checkRange row{i} {b}=true :=
  {rhs}

#print axioms plane{i}
end {ns}
'''
part.write_text(s)
