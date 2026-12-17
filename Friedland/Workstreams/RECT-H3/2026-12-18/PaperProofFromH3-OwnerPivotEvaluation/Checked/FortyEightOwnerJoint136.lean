import Mathlib.Analysis.Complex.Basic
import FortyEightOwnerCuts
import FortyEightOwnerElim

/-! The joint product lists are realized on one open of the original
first marks, for one fixed owner roster. -/
namespace RectangularH3.FortyEight
open Matrix Module MvPolynomial Set
noncomputable section
variable {r a b q : ℕ}

abbrev Roster136 (m : Fin b → ℕ) := Σ j, Fin (m j)

def ownerRows136 {K : Type*} (m : Fin b → ℕ) (e : Roster136 m ↪ Fin r)
    (x : Fin r × Fin a → K) : ∀ i, Matrix (Fin (m i)) (Fin a) K :=
  fun i => Matrix.of (fun j k => x (e ⟨i,j⟩,k))

theorem owner_joint_generic136 (m : Fin b → ℕ) (e : Roster136 m ↪ Fin r)
    (hm : ∀ i, m i + q ≤ a) :
    Contact.Generic (fun x : Fin r × Fin a → ℂ =>
      (∀ i, LinearIndependent ℂ ((ownerRows136 m e x i).row)) ∧
      ∃ f : Fin b → Fin q → Dual ℂ (Fin a → ℂ),
        (∀ i j, f i j ∈ ownerPlane (ownerRows136 m e x i)) ∧ Joint a f) := by
  classical
  let A := ownerRows136 (a := a) m e (MvPolynomial.X (R := ℂ))
  have hfree (M : ∀ i, Matrix (Fin (m i)) (Fin a) ℂ) :
      ∃ x : Fin r × Fin a → ℂ, ∀ i, (A i).map (eval x) = M i := by
    let g := e.prodMap (Function.Embedding.refl (Fin a))
    let f : Roster136 m × Fin a → ℂ := fun t => M t.1.1 t.1.2 t.2
    let x := Function.extend g f (fun _ => 0)
    refine ⟨x,?_⟩
    intro i
    ext j k
    change eval x (X (g (⟨i,j⟩,k))) = M i j k
    rw [eval_X]
    exact g.injective.extend_apply f (fun _ => 0) (⟨i,j⟩,k)
  have hmap (x : Fin r × Fin a → ℂ) (i : Fin b) :
      (A i).map (eval x) = ownerRows136 m e x i := by
    ext j k
    simp [A, ownerRows136]
  have hrank (i : Fin b) :
      Contact.Generic (fun x : Fin r × Fin a → ℂ => Function.Surjective ((A i).map (eval x)).mulVec) := by
    let u (j : Fin b) : Fin (m j) ↪ Fin a :=
      Fin.castLEEmb (show m j ≤ a from (Nat.le_add_right _ _).trans (hm j))
    obtain ⟨x,h⟩ := hfree (fun j => unitRows ℂ (u j))
    apply Contact.generic_surjective
    refine ⟨x,?_⟩
    rw [h]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,unitRows_gram ℂ (u i)⟩
  refine ((Contact.generic_forall hrank).and (generic_owner_lists m hm A hfree)).mono ?_
  rintro x ⟨h,⟨f,hf,hg⟩⟩
  simp_rw [hmap] at h hf
  exact ⟨fun i => LinearIndependent.of_comp (dotProductBilin ℂ ℂ)
    (surj_rows_li _ (h i)), f,hf,hg⟩

#print axioms owner_joint_generic136
end
end RectangularH3.FortyEight
