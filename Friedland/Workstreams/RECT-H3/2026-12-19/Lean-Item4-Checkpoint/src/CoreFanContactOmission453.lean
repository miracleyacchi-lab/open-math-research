import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped BigOperators
noncomputable section

variable {K V I : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def omittedContact453 (D : I → Submodule K V) (i : I) : Submodule K V :=
  ⨆ (j : {j : I // j≠i}), D j.val

/-- On a symmetric contact flag whose full span is smaller than the
number of labels, omitting any single label cannot decrease the span.
The proof uses a witness from each original plane, not independent
sampling of the planes. -/
theorem contact_omit_no_loss453
    (D : I → Submodule K V)
    (hSymm : ∀ i j, finrank K (omittedContact453 D i)=finrank K (omittedContact453 D j))
    (hSmall : finrank K ↥(⨆ i, D i) < Fintype.card I) :
    ∀ i, omittedContact453 D i=⨆ j, D j := by
  classical
  let S : Submodule K V := ⨆ i, D i
  let Q := omittedContact453 D
  have hle (i : I) : Q i≤S := by
    apply iSup_le
    intro j
    exact le_iSup D j.val
  intro i
  by_contra hne
  have hlt : finrank K (Q i)<finrank K S := by
    apply lt_of_le_of_ne (Submodule.finrank_mono (hle i))
    intro h
    exact hne (Submodule.eq_of_le_of_finrank_le (hle i) h.ge)
  have hn (j : I) : ¬ D j≤Q j := by
    intro hJ
    have hTop : S≤Q j := by
      apply iSup_le
      intro k
      by_cases hk : k=j
      · rwa [hk]
      · exact le_iSup (fun a : {k : I // k≠j} => D a.val) ⟨k,hk⟩
    have h := Submodule.finrank_mono hTop
    exact (not_le_of_gt hlt) ((hSymm i j).symm ▸ h)
  choose v hvD hvQ using fun j => SetLike.not_le_iff_exists.mp (hn j)
  let z : I → S := fun j => ⟨v j,(le_iSup D j) (hvD j)⟩
  have hz : LinearIndependent K z := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf j
    have hs : (∑ k, f k • v k)=0 := by
      have h := congrArg S.subtype hf
      simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,z] using h
    have ht := congrArg (Q j).mkQ hs
    simp only [map_sum,map_smul,map_zero] at ht
    rw [Finset.sum_eq_single j] at ht
    · have hnz : (Q j).mkQ (v j) ≠ 0 := by
        intro h
        exact hvQ j (by simpa using h)
      exact (smul_eq_zero.mp ht).resolve_right hnz
    · intro k _ hk
      have hk' : v k∈Q j := (le_iSup (fun a : {k : I // k≠j} => D a.val) ⟨k,hk⟩) (hvD k)
      have hz' : (Q j).mkQ (v k)=0 := by simpa using hk'
      rw [hz',smul_zero]
    · simp
  exact (not_le_of_gt hSmall) hz.fintype_card_le_finrank

#print axioms contact_omit_no_loss453
end
end RectangularH3.FortyEight.SmallWide
