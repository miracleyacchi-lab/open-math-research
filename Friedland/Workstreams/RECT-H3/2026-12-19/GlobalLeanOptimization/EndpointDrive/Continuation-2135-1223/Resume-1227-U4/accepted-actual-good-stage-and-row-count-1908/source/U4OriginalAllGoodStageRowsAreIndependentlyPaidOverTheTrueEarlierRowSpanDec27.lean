import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
namespace RectangularH3.PaperPencil
open Submodule
open scoped BigOperators Classical
noncomputable section

/-- If a stage's new literal row family is independent modulo the span
of *every* earlier row, the rows from all such good stages are jointly
independent. We never discard actual previous rows from the loss test. -/
theorem v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {g:ℕ} (m : Fin g→ℕ) (rows : ∀ i:Fin g,Fin (m i)→V)
    (W : Fin g→Submodule K V)
    (prev : ∀ i j:Fin g, i<j → ∀ h:Fin (m i),rows i h∈W j)
    (good : Fin g→Prop)
    (ok : ∀ i:Fin g,good i → ∀ c:Fin (m i)→K,
      (∑ h,c h • rows i h)∈W i → ∀ h,c h=0) :
    LinearIndependent K (fun p : Σ i:{i:Fin g // good i},Fin (m i.1) => rows p.1.1 p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c eq
  by_contra! bad
  obtain ⟨p,hp⟩:=bad
  let S : Finset {i:Fin g // good i} :=
    Finset.univ.filter (fun i=>∃ t:Fin (m i.1),c ⟨i,t⟩≠0)
  have sn:S.Nonempty:=⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨p.2,hp⟩⟩⟩
  let j:=S.max' sn
  have jm:j∈S:=Finset.max'_mem S sn
  let val (i:{i:Fin g // good i}):V:= ∑ t:Fin (m i.1),c ⟨i,t⟩ • rows i.1 t
  have es : ∑ i:{i:Fin g // good i},val i =0:=by
     simpa only [Fintype.sum_sigma,val] using eq
  have supportOutside : ∀ i:{i:Fin g // good i}, i∉S → val i=0:=by
    intro i hi
    have all (t:Fin (m i.1)):c ⟨i,t⟩=0:=by
      by_contra n
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨t,n⟩⟩)
    simp [val,all]
  have ssum : ∑ i∈S,val i=0:=by
    rw [←es]
    exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi=>supportOutside i hi
  have inprev : (∑ i∈S.erase j,val i)∈W j.1 := by
    apply (W j.1).sum_mem
    intro i hi
    have le : i≤j:=Finset.le_max' S i (Finset.mem_of_mem_erase hi)
    have neq:i≠j:=(Finset.mem_erase.mp hi).1
    have lt:i.1<j.1:=lt_of_le_of_ne le (fun h=>neq (Subtype.ext h))
    apply (W j.1).sum_mem
    intro t _
    exact (W j.1).smul_mem _ (prev i.1 j.1 lt t)
  have eqj : (∑ i∈S.erase j,val i)+val j=0:=
     (Finset.sum_erase_add _ _ jm).trans ssum
  have jj : val j∈W j.1 := by
     rw [eq_neg_of_add_eq_zero_right eqj]
     exact (W j.1).neg_mem inprev
  have allzero:=ok j.1 j.2 (fun t=>c ⟨j,t⟩) jj
  obtain ⟨t,ht⟩:=(Finset.mem_filter.mp jm).2
  exact ht (allzero t)

#print axioms v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27
end
end RectangularH3.PaperPencil
