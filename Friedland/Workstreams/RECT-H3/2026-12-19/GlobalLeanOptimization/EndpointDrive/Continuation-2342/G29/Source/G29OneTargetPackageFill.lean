import G29OneTargetFullSpark
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Complex.Basic

namespace RectangularH3.G29OneTarget
open scoped BigOperators

private theorem li_of_disjoint_support {I J A : Type*} [Fintype I] [Fintype J]
    (L R : Set A) (hd : Disjoint L R)
    (u : I → A → ℂ) (v : J → A → ℂ)
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (h1 : ∀ i a, a ∉ L → u i a=0) (h2 : ∀ j a, a ∉ R → v j a=0) :
    LinearIndependent ℂ (Sum.elim u v) := by
  classical
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro x y h
  have hsum (a : A) : (∑ i, x (.inl i) * u i a) + (∑ j, x (.inr j) * v j a) =
      (∑ i, y (.inl i) * u i a) + (∑ j, y (.inr j) * v j a) := by
    have he := congrFun h a
    simpa [Fintype.linearCombination_apply, Fintype.sum_sum_type] using he
  have hl : Fintype.linearCombination ℂ u (x ∘ Sum.inl) =
      Fintype.linearCombination ℂ u (y ∘ Sum.inl) := by
    funext a
    by_cases ha : a ∈ L
    · have hb : a ∉ R := fun haR => Set.disjoint_left.mp hd ha haR
      simpa [Fintype.linearCombination_apply, h2, hb] using hsum a
    · simp [Fintype.linearCombination_apply, h1, ha]
  have hr : Fintype.linearCombination ℂ v (x ∘ Sum.inr) =
      Fintype.linearCombination ℂ v (y ∘ Sum.inr) := by
    funext a
    by_cases ha : a ∈ R
    · have hb : a ∉ L := fun haL => Set.disjoint_left.mp hd haL ha
      simpa [Fintype.linearCombination_apply, h1, hb] using hsum a
    · simp [Fintype.linearCombination_apply, h2, ha]
  funext i
  cases i with
  | inl i => exact congrFun (hu.fintypeLinearCombination_injective hl) i
  | inr i => exact congrFun (hv.fintypeLinearCombination_injective hr) i

/-- One reserve evaluation and the truncated kernel columns, followed by the
ordinary columns of the fillers chosen from distinct original labels. -/
noncomputable def reserveAndFillCoeffs {J I W : Type*} (u : J) (A : Set J)
    (w : W → J → ℂ) (fill : I ↪ J) : (Unit ⊕ W) ⊕ I → J → ℂ := by
  classical
  exact Sum.elim (Sum.elim (fun _ => Pi.single u 1)
    (fun i a => if a ∈ A ∧ a ≠ u then w i a else 0))
    (fun i => Pi.single (fill i) 1)

theorem reserve_and_fill_independent {J I W : Type*} [Fintype J] [Fintype I] [Fintype W]
    (u : J) (A : Set J) (hu : u∈A)
    (w : W → J → ℂ)
    (hw : LinearIndependent ℂ (fun i (a : {j // j∈A ∧ j≠u}) => w i a.val))
    (fill : I ↪ J) (hf : ∀ j, fill j ∉ A) :
    LinearIndependent ℂ (reserveAndFillCoeffs u A w fill) := by
  classical
  let w' : W → J → ℂ := fun i a => if a ∈ A ∧ a ≠ u then w i a else 0
  let B := {j : J | j∈A ∧ j≠u}
  have hwi : LinearIndependent ℂ w' := by
    let restriction : (J → ℂ) →ₗ[ℂ] (B → ℂ) :=
      { toFun := fun x j => x j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply LinearIndependent.of_comp (f := restriction)
    have he : restriction ∘ w' = (fun i (a : B) => w i a.val) := by
      funext i a
      exact if_pos a.2
    rwa [he]
  let e := Pi.basisFun ℂ J
  have hlu : LinearIndependent ℂ (fun _ : Unit => (Pi.single u (1 : ℂ) : J → ℂ)) := by
    have hh := e.linearIndependent.comp (fun _ : Unit => u) (fun a b _ => Subsingleton.elim a b)
    simpa only [e, Function.comp_def, Pi.basisFun_apply] using hh
  have hlv : LinearIndependent ℂ (fun j => (Pi.single (fill j) (1 : ℂ) : J → ℂ)) := by
    simpa only [e, Function.comp_def, Pi.basisFun_apply] using e.linearIndependent.comp fill fill.injective
  have hh : LinearIndependent ℂ (Sum.elim (fun _ : Unit => Pi.single u (1 : ℂ)) w') := by
    refine li_of_disjoint_support ({u} : Set J) B ?_ _ _ hlu hwi ?_ ?_
    · rw [Set.disjoint_left]
      intro a ha hb
      exact hb.2 (Set.mem_singleton_iff.mp ha)
    · intro i j h
      have he : j≠u := fun hh => h (by simp [hh])
      simp [Pi.single_apply, he]
    · intro i j h
      exact if_neg h
  unfold reserveAndFillCoeffs
  refine li_of_disjoint_support A (Set.range fill) ?_ _ _ hh hlv ?_ ?_
  · rw [Set.disjoint_left]
    intro a ha hr
    obtain ⟨i,rfl⟩ := hr
    exact hf i ha
  · intro i j hj
    cases i with
    | inl i =>
      have he : j≠u := fun hh => hj (by simpa [hh] using hu)
      simp [Pi.single_apply, he]
    | inr i => exact if_neg (fun h => hj h.1)
  · intro i j hj
    have he : j≠fill i := fun he => hj ⟨i,he.symm⟩
    simp [Pi.single_apply, he]

#print axioms reserve_and_fill_independent
end RectangularH3.G29OneTarget
