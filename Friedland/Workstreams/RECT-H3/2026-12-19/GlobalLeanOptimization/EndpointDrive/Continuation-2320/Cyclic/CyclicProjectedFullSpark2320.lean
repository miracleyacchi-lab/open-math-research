import CyclicNativeRawGuard2320
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace RectangularH3.G29OneTarget
open scoped BigOperators

/-- Independence of original Yn and selected Yi columns implies
independence after passing to the honest quotient by the Yn span. -/
theorem independent_own_through_next_quotient2320
    {F U I J : Type*} [Field F] [AddCommGroup U] [Module F U] [Fintype I] [Fintype J]
    (v : I → U) (w : J → U) (h : LinearIndependent F (Sum.elim v w)) :
    LinearIndependent F (fun j => (Submodule.span F (Set.range v)).mkQ (w j)) := by
  let V := Submodule.span F (Set.range v)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hQ : V.mkQ (∑ j, c j • w j) = 0 := by
    simp only [map_sum,map_smul]
    exact hc
  have hm : (∑ j, c j • w j) ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hQ
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  have hsum : (∑ k, Sum.elim (fun i => -d i) c k • Sum.elim v w k) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,neg_smul,Finset.sum_neg_distrib,hd,neg_add_cancel]
  intro j
  exact Fintype.linearIndependent_iff.mp h _ hsum (.inr j)

/-- All physical F_i full-spark conditions follow from the checked
common Y guard, using real successor span and original labels. -/
theorem g29_projected_full_spark2320 (t : RawYZ2320 → ℂ) (ht : G29RawFrame2320 t)
    (i : Fin 25) (s : YChoice2320 i) :
    LinearIndependent ℂ (fun j : Fin (K (ownerNext2320 i).val) =>
      (Submodule.span ℂ (Set.range (fun k : Fin (M (ownerNext2320 i).val) =>
        fun l => t (rawYIndex2320 (nativeLabel (ownerNext2320 i) k) l)))).mkQ
          (fun l => t (rawYIndex2320 (nativeLabel i (s j)) l))) := by
  let v (j : Fin (M (ownerNext2320 i).val)) (l : Fin 47) :=
    t (rawYIndex2320 (nativeLabel (ownerNext2320 i) j) l)
  let w (j : Fin (K (ownerNext2320 i).val)) (l : Fin 47) :=
    t (rawYIndex2320 (nativeLabel i (s j)) l)
  have he : Sum.elim v w = (fun j => fun l => t (rawYIndex2320 (yLabels2320 i s j) l)) := by
    funext j
    rcases j with j|j <;> rfl
  have hh : LinearIndependent ℂ (Sum.elim v w) := by
    rw [he]
    exact ht.1 i s
  exact independent_own_through_next_quotient2320 v w hh

#print axioms independent_own_through_next_quotient2320
#print axioms g29_projected_full_spark2320
end RectangularH3.G29OneTarget
