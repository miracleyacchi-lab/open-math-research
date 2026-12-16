import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
FORTYEIGHT §3: ordered pivots after a cut. In a quotient by an arbitrary
cut C, each pivot of the projected list costs one unit of codimension.
Every other position can be corrected using strictly earlier positions,
without making any choice of independent or generic cuts.
-/
namespace RectangularH3.FortyEight
open Module Finset
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q : ℕ}

def before (K : Type*) [Field K] [Module K V] (f : Fin q → V) (j : Fin q) :
    Submodule K V := Submodule.span K (f '' Set.Iio j)

theorem pivot_bound (K : Type*) [Field K] [Module K V]
    (f : Fin q → V) (lost : Finset (Fin q))
    (hp : ∀ j ∈ lost, f j ∉ before K f j)
    (P : Submodule K V) [FiniteDimensional K P] (hf : ∀ j, f j ∈ P) :
    lost.card ≤ finrank K P := by
  classical
  let F : lost → V := fun j => f j.val
  have hI : LinearIndependent K F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hne
    let supp := Finset.univ.filter fun i : lost => c i ≠ 0
    obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image supp (fun i => i.val)
      ⟨j,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
    have hn := (mem_filter.mp hm).2
    let S := before K f m.val
    have hrest : ∑ i ∈ univ.erase m, c i • F i ∈ S := by
      apply S.sum_mem
      intro i hi
      by_cases hz : c i = 0
      · rw [hz, zero_smul]
        exact S.zero_mem
      have hle : i.val ≤ m.val := hmax i (mem_filter.mpr ⟨mem_univ _,hz⟩)
      have hlt : i.val < m.val :=
        lt_of_le_of_ne hle (fun e => (mem_erase.mp hi).1 (Subtype.ext e))
      exact S.smul_mem _ (Submodule.subset_span ⟨i.val,hlt,rfl⟩)
    rw [← Finset.add_sum_erase _ _ (mem_univ m)] at hc
    apply hp m.val m.property
    apply (S.smul_mem_iff hn).mp
    change c m • F m ∈ S
    rw [eq_neg_of_add_eq_zero_left hc]
    exact S.neg_mem hrest
  let F' : lost → P := fun j => ⟨F j,hf j.val⟩
  have hI' : LinearIndependent K F' := LinearIndependent.of_comp P.subtype hI
  simpa only [Fintype.card_coe] using hI'.fintype_card_le_finrank

/-- A last-pivot family for the cut. The loss is measured in the given
parent plane, not in the full ambient vector space. -/
theorem cut_forms (P C : Submodule K V) [FiniteDimensional K P]
    (f : Fin q → V) (hf : ∀ j, f j ∈ P) :
    ∃ (lost : Finset (Fin q)) (u : Fin q → V),
      lost.card ≤ finrank K (P.map C.mkQ) ∧
      (∀ j, u j ∈ C) ∧ (∀ j, u j ∈ P) ∧
      ∀ j, j ∉ lost → f j - u j ∈ before K f j := by
  classical
  let g := C.mkQ ∘ f
  let lost := univ.filter fun j => g j ∉ before K g j
  have hcard : lost.card ≤ finrank K (P.map C.mkQ) :=
    pivot_bound K g lost (fun _ h => (mem_filter.mp h).2) (P.map C.mkQ)
      (fun j => Submodule.mem_map.mpr ⟨f j,hf j,rfl⟩)
  have hu (j : Fin q) : ∃ v : V, v ∈ C ∧ v ∈ P ∧ (j ∉ lost → f j - v ∈ before K f j) := by
    by_cases h : j ∈ lost
    · exact ⟨0,C.zero_mem,P.zero_mem,fun nh => (nh h).elim⟩
    have hmem : g j ∈ before K g j := by
      by_contra h'
      exact h (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have he : before K g j = (before K f j).map C.mkQ := by
      rw [before,before,Submodule.map_span,Set.image_image]
      rfl
    rw [he,Submodule.mem_map] at hmem
    obtain ⟨w,hw,heq⟩ := hmem
    have hle : before K f j ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,_,rfl⟩
      exact hf k
    refine ⟨f j - w,?_,P.sub_mem (hf j) (hle hw),?_⟩
    · apply (Submodule.Quotient.mk_eq_zero C).mp
      rw [← C.mkQ_apply,map_sub,heq]
      exact sub_self _
    · intro _
      simpa only [sub_sub_cancel] using hw
  choose u hc hp hu' using hu
  exact ⟨lost,u,hcard,hc,hp,hu'⟩

#print axioms pivot_bound
#print axioms cut_forms

end
end RectangularH3.FortyEight
