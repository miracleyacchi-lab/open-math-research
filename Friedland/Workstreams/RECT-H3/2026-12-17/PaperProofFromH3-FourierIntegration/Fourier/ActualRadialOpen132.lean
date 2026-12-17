import MixedContactStationary
import ContactColumns
import Mathlib.LinearAlgebra.StdBasis

/-! Generic independence of the actual marked radials. The only
hypothesis is room for their distinct coordinate positions. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial
noncomputable section
variable {r a b c : ℕ}

def radialMatrix132 :
    Matrix (Fin b × Fin a) (Fin r) (MvPolynomial (Marks r a b c) ℂ) :=
  fun p l => X (.inl (l,.inr p.1)) * X (.inl (l,.inl p.2))

def radialWitness132 (g : Fin r ↪ (Fin b × Fin a)) : Marks r a b c → ℂ
  | .inl (l,.inl i) => if i = (g l).2 then 1 else 0
  | .inl (l,.inr j) => if j = (g l).1 then 1 else 0
  | .inr _ => 0

theorem radialMatrix_eval132 (z : Marks r a b c → ℂ) (l : Fin r) (p : Fin b × Fin a) :
    ((radialMatrix132 (c := c)).map (eval z)).col l p =
      radial (xAt z l) (yAt z l) p.1 p.2 := by
  simp [radialMatrix132,radial,xAt,yAt,Matrix.col,Matrix.map_apply]

theorem radialMatrix_witness132 (g : Fin r ↪ (Fin b × Fin a)) :
    Function.Injective ((radialMatrix132 (c := c)).map (eval (radialWitness132 g))).mulVec := by
  classical
  apply Matrix.mulVec_injective_iff.mpr
  have he (l : Fin r) : ((radialMatrix132 (c := c)).map (eval (radialWitness132 g))).col l =
      (Pi.single (g l) (1:ℂ) : (Fin b × Fin a) → ℂ) := by
    funext p
    rw [radialMatrix_eval132]
    change (if p.1 = (g l).1 then (1:ℂ) else 0) * (if p.2 = (g l).2 then 1 else 0) = _
    by_cases h : p = g l
    · subst p; simp
    · have hne : ¬(p.1 = (g l).1 ∧ p.2 = (g l).2) := fun hh =>
        h (Prod.ext hh.1 hh.2)
      rcases not_and_or.mp hne with hj|hi
      · simp [hj,Pi.single_eq_of_ne h]
      · simp [hi,Pi.single_eq_of_ne h]
  rw [funext he]
  exact (Pi.linearIndependent_single_one (Fin b × Fin a) ℂ).comp g g.injective

theorem actual_radial_open132 (hroom : r ≤ a*b) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))) := by
  have hc : Fintype.card (Fin r) ≤ Fintype.card (Fin b × Fin a) := by
    simpa [Nat.mul_comm] using hroom
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  apply (Contact.generic_injective (radialMatrix132 (c := c))
    ⟨radialWitness132 g,radialMatrix_witness132 g⟩).mono
  intro z hz
  let f : PairSpace a b →ₗ[ℂ] ((Fin b × Fin a) → ℂ) :=
    { toFun := fun v p => v p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp f
  have he :
      f ∘ (fun l => radial (xAt z l) (yAt z l)) =
        ((radialMatrix132 (c := c)).map (eval z)).col := by
    funext l p
    exact (radialMatrix_eval132 z l p).symm
  rw [he]
  exact Matrix.mulVec_injective_iff.mp hz

#print axioms radialMatrix_witness132
#print axioms actual_radial_open132
end
end RectangularH3.FortyEight.Mixed
