import PaperTwoMarkCoordinates74
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped BigOperators
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K]
variable {a b : ℕ}

abbrev PairCell74 (a b : ℕ) := Fin a × Fin b
abbrev TailVar74 (a b : ℕ) := (Fin (a-2) × Fin (b-2)) × (Fin a ⊕ Fin b)

def unpad74 (p : PairCell74 a b) (h : ¬ (p.1.val < 2 ∨ p.2.val < 2)) :
    Fin (a-2) × Fin (b-2) :=
  (⟨p.1.val-2,by have := p.1.isLt; omega⟩,
   ⟨p.2.val-2,by have := p.2.isLt; omega⟩)

theorem pad_unpad74 (ha : 2 ≤ a) (hb : 2 ≤ b) (p : PairCell74 a b)
    (h : ¬ (p.1.val < 2 ∨ p.2.val < 2)) :
    tailCell74 ha hb (unpad74 p h)=p := by
  apply Prod.ext
  · apply Fin.ext; change p.1.val-2+2=p.1.val; omega
  · apply Fin.ext; change p.2.val-2+2=p.2.val; omega

noncomputable def twoMarkRows74 : Matrix (PairCell74 a b) (PairCell74 a b) (MvPolynomial (TailVar74 a b) K) :=
  Matrix.of fun p q =>
    if h : p.1.val<2 ∨ p.2.val<2 then (if p=q then 1 else 0)
    else MvPolynomial.X (unpad74 p h, Sum.inl q.1) * MvPolynomial.X (unpad74 p h, Sum.inr q.2)

def twoMark_seed74 (ha : 2≤a) (hb : 2≤b) : TailVar74 a b → K :=
  fun s => Sum.elim
    (fun i => if i=(tailCell74 ha hb s.1).1 then 1 else 0)
    (fun j => if j=(tailCell74 ha hb s.1).2 then 1 else 0) s.2

theorem twoMark_eval_seed74 (ha : 2≤a) (hb : 2≤b) :
    (twoMarkRows74 (K:=K)).map (MvPolynomial.eval (twoMark_seed74 ha hb)) = 1 := by
  ext p q
  change MvPolynomial.eval (twoMark_seed74 ha hb) (twoMarkRows74 p q) = (1 : Matrix _ _ K) p q
  by_cases h : p.1.val<2 ∨ p.2.val<2
  · simp only [twoMarkRows74, Matrix.of_apply, dif_pos h]
    by_cases he : p=q
    · subst q
      simp
    · simp [he]
  · have hp := pad_unpad74 ha hb p h
    simp only [twoMarkRows74,Matrix.of_apply,dif_neg h,map_mul,MvPolynomial.eval_X,
      twoMark_seed74,Sum.elim_inl,Sum.elim_inr,hp]
    by_cases hEq : q=p
    · subst q
      simp
    · rw [Matrix.one_apply_ne (Ne.symm hEq)]
      by_cases hj : q.1 = p.1
      · have hk : q.2 ≠ p.2 := fun hk => hEq (Prod.ext hj hk)
        simp [hj,hk]
      · simp [hj]

theorem twoMark_det_nonzero74 (ha : 2≤a) (hb : 2≤b) :
    (twoMarkRows74 (a:=a) (b:=b) (K:=K)).det ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (twoMark_seed74 (K:=K) ha hb)) h
  rw [map_zero,RingHom.map_det] at he
  change ((twoMarkRows74 (K:=K)).map (MvPolynomial.eval (twoMark_seed74 ha hb))).det=0 at he
  rw [twoMark_eval_seed74 ha hb,Matrix.det_one] at he
  exact one_ne_zero he

theorem twoMark_span_of_det74 (r : TailVar74 a b → K)
    (h : MvPolynomial.eval r (twoMarkRows74 (K:=K)).det ≠ 0) :
    Submodule.span K (Set.range (((twoMarkRows74 (K:=K)).map (MvPolynomial.eval r)).row)) = ⊤ := by
  rw [RingHom.map_det] at h
  change ((twoMarkRows74 (K:=K)).map (MvPolynomial.eval r)).det ≠ 0 at h
  have hi : LinearIndependent K (((twoMarkRows74 (K:=K)).map (MvPolynomial.eval r)).row) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  exact hi.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card K).symm

end
#print axioms twoMark_det_nonzero74
#print axioms twoMark_span_of_det74
end RectangularH3.Paper
