import FAR5PackedActualRowIdentificationV22039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5

/-- One actual matrix read per packed row. The tested entries are the
canonical scalar residues of the genuine field matrix, not a separately
trusted natural table or a matrix-rank predicate. -/
theorem actualZModMatrixRead2039 {m n p:Nat} [NeZero p]
    (A:Matrix (Fin m) (Fin n) (ZMod p)) (R:Fin m→Nat)
    (width:∀i,R i<p^n)
    (test:∀i,encodeActualRow2039 p n (fun j=>(A i j).val)=R i) :
    A=natRectMatrix p (fun i j=>radixDigit p (R i) j) := by
  have hp:0<p:=Nat.pos_of_ne_zero (NeZero.ne p)
  ext i j
  have h:=congrFun (actualRowRead2039 hp (fun j=>(A i j).val) (R i)
    (fun j=>ZMod.val_lt _) (width i) (test i)) j
  change A i j=(radixDigit p (R i) j:ZMod p)
  rw [h,ZMod.natCast_zmod_val]

#print axioms actualZModMatrixRead2039
end FACombo.R5
