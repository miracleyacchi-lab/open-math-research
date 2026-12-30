import FBRadixProduct
import FBPackedPhysicalProduct

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5

/-- Linear low-digit row packing for actual nonnegative scalar rows.
No repeated exponentiation and no matrix multiplication in this
identification gate. This is only a checking accelerator. -/
def encodeActualRow2039 (B:Nat) : (n:Nat)→(Fin n→Nat)→Nat
  | 0,_=>0
  | n+1,v=>v 0+B*encodeActualRow2039 B n (fun j=>v j.succ)

theorem encodeActualRow_eq2039 (B n:Nat) (v:Fin n→Nat) :
    encodeActualRow2039 B n v=packNat B v := by
  induction n with
  | zero => simp [encodeActualRow2039,packNat]
  | succ n ih =>
    rw [encodeActualRow2039,packNat_succ,ih]

/-- A supplied packed coefficient row is exactly the actual natural
row after one packed integer equality, canonical digit bounds and
the known bounded length. No trust in a separately supplied decoded
matrix. -/
theorem actualRowRead2039 {n p:Nat} (hp:0<p)
    (v:Fin n→Nat) (z:Nat)
    (hv:∀j,v j<p) (hz:z<p^n)
    (he:encodeActualRow2039 p n v=z) :
    (radixDigit p z : Fin n→Nat)=v := by
  apply packNat_inj hp
  · intro j
    exact Nat.mod_lt _ hp
  · exact hv
  · rw [packNat_digits hp z hz,←encodeActualRow_eq2039]
    exact he.symm

/-- The exact actual ZMod matrix is the literal packed row table.
Arithmetic entry values are original nonnegative residues, not
rank assumptions. This allows one compressed equality per row
instead of evaluating every high-radix decoder independently. -/
theorem actualNatMatrixRead2039 {m n p:Nat} (hp:0<p)
    (A:Fin m→Fin n→Nat) (R:Fin m→Nat)
    (bound:∀i j,A i j<p) (width:∀i,R i<p^n)
    (test:∀i,encodeActualRow2039 p n (A i)=R i) :
    natRectMatrix p A=natRectMatrix p (fun i j=>radixDigit p (R i) j) := by
  ext i j
  have h:=congrFun (actualRowRead2039 hp (A i) (R i) (bound i) (width i) (test i)) j
  exact congrArg (fun z:Nat=>(z:ZMod p)) h.symm

#print axioms encodeActualRow_eq2039
#print axioms actualRowRead2039
#print axioms actualNatMatrixRead2039
end FACombo.R5
