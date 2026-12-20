from pathlib import Path
import json,sys,re
w=Path(sys.argv[1]); B=2**32; prime=1009
cases=json.loads((w/'generated/fivecore.json').read_text())
for key in sys.argv[2:]:
 module='FiveCore_'+key
 f=w/'src'/(module+'Arrays.lean')
 s=f.read_text().replace('import Mathlib.LinearAlgebra.Matrix.Notation','import FiveCorePackedSquare\nimport FiveCorePolesModularRank\nimport Mathlib.Tactic.FinCases\nimport Mathlib.LinearAlgebra.Matrix.Notation')
 # No full-size duplicate multiplication/readback. Connect to the selected
 # entries of the original coefficient formula itself.
 for th in ('cotangentReadback','cotangentCheck'):
  s,n=re.subn(r'^theorem '+th+r'[^\n]*:= by\n  decide \+kernel\n\n','',s,flags=re.M); assert n==1
 d=cases[key]; c=d['cotangentCert']; I=c['inverse']; A=[d['scaledModMatrix'][i] for i in c['selectedRows']]; n=c['cols']
 raw=[[sum(x*y for x,y in zip(row,col)) for col in zip(*A)] for row in I]
 assert all(raw[i][j]%prime==int(i==j) and raw[i][j]<B for i in range(n) for j in range(n))
 carry=[(raw[i][j]-int(i==j))//prime for i in range(n) for j in range(n)]
 pack=[sum(a*B**j for j,a in enumerate(row)) for row in A]
 def vec(xs):return '#['+','.join(map(str,xs))+']'
 proof=f'''
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def exactMinor : Matrix (Fin {n}) (Fin {n}) (ZMod 1009) :=
  (cotangentInt.map (Int.castRingHom (ZMod 1009))).submatrix cotangentRows id
def sourcePackedArray : Array ℕ := {vec(pack)}
def carryArray : Array ℕ := {vec(carry)}
def sourcePacked (i : Fin {n}) : ℕ := sourcePackedArray.getD i.val 0
def carry (i j : Fin {n}) : ℕ := carryArray.getD (i.val*{n}+j.val) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem sourcePackedReadback (i : Fin {n}) :
    pack radix (List.ofFn (fun j => (exactMinor i j).val)) = sourcePacked i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem packedCarryBound (i j : Fin {n}) :
    (if i=j then 1 else 0) + 1009 * carry i j < radix := by
  -- Compare against the literal check by rows, not against a matrix product.
  revert j
  fin_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem packedDot (i : Fin {n}) :
    (∑ k : Fin {n}, (cotangentInv i k).val * sourcePacked k) =
      radix^i.val + 1009 * pack radix (List.ofFn (carry i)) := by
  fin_cases i <;> decide +kernel

theorem actualCotangentCheck : cotangentInv * exactMinor = 1 :=
  exact_inverse_of_packed_rows (by decide) exactMinor cotangentInv sourcePacked carry
    sourcePackedReadback packedCarryBound packedDot

theorem cotangentCharZero :
    Function.Injective (cotangentInt.map (Int.castRingHom ℂ)).mulVec :=
  injective_int_cotangent_of_mod_rows cotangentInt cotangentRows cotangentInv actualCotangentCheck

#print axioms actualCotangentCheck
#print axioms cotangentCharZero
'''
 at=s.rfind('end RectH3.Generated.')
 (w/'src'/(module+'Packed.lean')).write_text(s[:at]+proof+'\n'+s[at:])
