import SplitPolynomialHead160
import SplitThirdSeat159

namespace RectangularH3.SmallWide.Split160
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
noncomputable section
variable {r b s : ℕ}

def markRows {n : ℕ} (i : Fin n → Fin r) :
    Matrix (Fin n) (Fin b) (MvPolynomial (RawVar r b) ℂ) :=
  fun j t => rawPoly (i j) t

/-- One chosen projected complementary minor is nonzero on the literal
common raw variables. Use separate owners and donors on disjoint coordinate
axes; this does not require the donor quotient to be chosen afterwards. -/
theorem projected_gate_nonzero
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b)
    (own : Fin s ↪ Fin r) (inc : Fin (b-s) ↪ Fin r)
    (hdisj : ∀ i j, own i ≠ inc j) :
    (markRows (b:=b) inc * polyHead E (markRows own)).det ≠ 0 := by
  classical
  let idx : Fin s ⊕ Fin (b-s) → Fin r := Sum.elim own inc
  have hi : Function.Injective idx := by
    intro x y h
    cases x with
    | inl j =>
      cases y with
      | inl k => exact congrArg Sum.inl (own.injective h)
      | inr k => exact False.elim (hdisj j k h)
    | inr j =>
      cases y with
      | inl k => exact False.elim (hdisj k j h.symm)
      | inr k => exact congrArg Sum.inr (inc.injective h)
  let p : RawVar r b → ℂ := fun xy =>
    if ∃ t, idx t=xy.1 ∧ E t=xy.2 then 1 else 0
  have hr (i j : Fin s ⊕ Fin (b-s)) :
      eval p (rawPoly (idx i) (E j)) = if i=j then 1 else 0 := by
    simp only [rawPoly,eval_X,p]
    by_cases h : i=j
    · subst j
      simp
    · simp [hi.eq_iff,E.injective.eq_iff,h]
  let X := (markRows (b:=b) own).map (eval p)
  let Y := (markRows (b:=b) inc).map (eval p)
  have hA : pivotBlock E X = 1 := by
    ext i j
    simpa [pivotBlock,X,markRows,Matrix.one_apply,idx] using hr (.inl i) (.inl j)
  have hY (i : Fin (b-s)) (j : Fin s ⊕ Fin (b-s)) :
      Y i (E j) = if (.inr i : Fin s ⊕ Fin (b-s)) = j then 1 else 0 :=
    hr (.inr i) j
  have hG (i j : Fin (b-s)) :
      literalHeadQuotient E X (E (.inr i)) j = (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j := by
    change clearedHead (pivotBlock E X) (restBlock E X) (E.symm (E (.inr i))) j = _
    rw [E.symm_apply_apply,hA]
    change (1 : Matrix (Fin s) (Fin s) ℂ).det *
      (1 : Matrix (Fin (b-s)) (Fin (b-s)) ℂ) i j = _
    rw [Matrix.det_one,one_mul]
  have hM : Y * literalHeadQuotient E X = 1 := by
    ext i j
    change (∑ v, Y i v * literalHeadQuotient E X v j) = _
    rw [← E.sum_comp,Fintype.sum_sum_type]
    simp [hY,hG,ite_mul]
  intro hz
  have hh := congrArg (eval p) hz
  rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,
    Matrix.map_mul,eval_polyHead] at hh
  change (Y * literalHeadQuotient E X).det = 0 at hh
  rw [hM,Matrix.det_one] at hh
  exact one_ne_zero hh

#print axioms projected_gate_nonzero
end
end RectangularH3.SmallWide.Split160
