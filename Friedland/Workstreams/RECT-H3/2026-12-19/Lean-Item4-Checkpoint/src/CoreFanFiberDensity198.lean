import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval

/-! A nonzero joint record guard specializes to a nonzero scalar guard
on a chosen *actual* base record. Thus separate sources of opening can
be combined without silently choosing incompatible base points. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial

variable {K X Y : Type*} [Field K]

noncomputable def scalarSpecialize198 (y : Y → K) (P : MvPolynomial (X ⊕ Y) K) : MvPolynomial X K :=
  MvPolynomial.map (eval y) (sumRingEquiv K X Y P)

theorem eval_scalarSpecialize198 (x : X → K) (y : Y → K) (P : MvPolynomial (X ⊕ Y) K) :
    eval x (scalarSpecialize198 y P)=eval (Sum.elim x y) P := by
  unfold scalarSpecialize198
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumRingEquiv_C]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hi =>
    cases i with
    | inl z => simp [map_mul,hi,sumRingEquiv_X_inl]
    | inr z => simp [map_mul,hi,sumRingEquiv_X_inr]

theorem coreFan_fiber_density198
    (base : (Y → K) → Prop) (realize : (X → K) → (Y → K) → Prop)
    (base_open : ∀ G : MvPolynomial Y K, G ≠ 0 → ∃ y, base y ∧ eval y G ≠ 0)
    (fiber_open : ∀ y, base y → ∀ G : MvPolynomial X K, G ≠ 0 →
      ∃ x, realize x y ∧ eval x G ≠ 0)
    (P : MvPolynomial (X ⊕ Y) K) (hp : P ≠ 0) :
    ∃ x y, base y ∧ realize x y ∧ eval (Sum.elim x y) P ≠ 0 := by
  classical
  let F := sumRingEquiv K X Y P
  have hF : F ≠ 0 := by
    intro h
    exact hp ((sumRingEquiv K X Y).injective (h.trans (map_zero _).symm))
  have hcoef : ∃ d : X →₀ ℕ, coeff d F ≠ 0 := by
    by_contra! h
    apply hF
    apply MvPolynomial.ext
    intro d
    rw [h,coeff_zero]
  obtain ⟨d,hd⟩ := hcoef
  obtain ⟨y,hy,hyG⟩ := base_open (coeff d F) hd
  have hyP : scalarSpecialize198 y P ≠ 0 := by
    intro h
    apply hyG
    have he := congrArg (coeff d) h
    simpa only [scalarSpecialize198,coeff_map,coeff_zero,F] using he
  obtain ⟨x,hxy,hx⟩ := fiber_open y hy _ hyP
  exact ⟨x,y,hy,hxy,(eval_scalarSpecialize198 x y P) ▸ hx⟩

#print axioms coreFan_fiber_density198
end RectangularH3.FortyEight.SmallWide
