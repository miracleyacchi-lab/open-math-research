import ProjectiveRawMap

/-! A single actual polynomial family in which all output tests can
be intersected. No compatibility assumption on the different local
parameter witnesses is necessary. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L C : Type*} [Field K] [Infinite K] [Fintype C] [DecidableEq C]
  [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
  {O D : C → Type*} [∀ j,Fintype (O j)] [∀ j,Fintype (D j)] [∀ j,DecidableEq (D j)]

def chartGood (p : ChartInputs H L C K D) : Prop :=
  (blockDiagonal p.1).det≠0 ∧ p.2.1.det≠0 ∧ ∀ j,(p.2.2 j).det≠0

/-- Both actual ambient bases and all quotient frames are valid
simultaneously on a nonempty principal open. -/
theorem generic_chart_good :
    Contact.Generic (fun x : RawVariables H L C D→K =>
      chartGood (ChartInputs.map (rawInputs K H L C D) (eval x))) := by
  classical
  let p := rawInputs K H L C D
  let G := (blockDiagonal p.1).det * p.2.1.det * ∏ j,(p.2.2 j).det
  have heq (x : RawVariables H L C D→K) :
      eval x G = (blockDiagonal (ChartInputs.map p (eval x)).1).det *
        (ChartInputs.map p (eval x)).2.1.det *
        ∏ j,((ChartInputs.map p (eval x)).2.2 j).det := by
    simp only [G,map_mul,map_prod,RingHom.map_det,RingHom.mapMatrix_apply,ChartInputs.map,
      blockDiagonal_map _ (eval x) (map_zero _)]
  have h1 : ∃ x : RawVariables H L C D→K, eval x G=1 := by
    obtain ⟨x,hx⟩ := input_free ((1,1,1) : ChartInputs H L C K D)
    refine ⟨x,?_⟩
    rw [heq,show ChartInputs.map p (eval x) = (1,1,1) from hx]
    simp [blockDiagonal_one]
  refine ⟨G,?_ ,?_⟩
  · intro hz
    obtain ⟨x,hx⟩ := h1
    rw [hz,map_zero] at hx
    exact zero_ne_one hx
  · intro x hx
    rw [heq] at hx
    rcases mul_ne_zero_iff.mp hx with ⟨h,hp⟩
    exact ⟨(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2,
      fun j => Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _)⟩

/-- Local full ranks for the concrete output matrices imply one valid
chart at which the actual full marked differential is onto.  This
statement separates the exact local witness obligations from the global
parameter compatibility step. -/
theorem projective_common_chart (es : H↪C) (eb : ∀ j,O j⊕D j≃Axis H L)
    (hw : ∀ j : C, ∃ p : ChartInputs H L C K D, ∃ J : Matrix (Axis H L×C) (Axis H L×C) K,
      (rawChart es eb p).basis*J=1 ∧
      Function.Surjective (localRows (actualMatrix (rawChart es eb p) J) j).mulVec) :
    ∃ p : ChartInputs H L C K D, ∃ J : Matrix (Axis H L×C) (Axis H L×C) K,
      chartGood p ∧ (rawChart es eb p).basis*J=1 ∧
      Function.Surjective (actualMatrix (rawChart es eb p) J).mulVec := by
  classical
  let p := rawInputs K H L C D
  have hg : Contact.Generic (fun x : RawVariables H L C D→K => chartGood (ChartInputs.map p (eval x))) :=
    generic_chart_good
  have hv : Contact.Generic (fun x : RawVariables H L C D→K =>
      ((rawChart es eb p).map (eval x)).basis.det≠0 ∧
      Exclusive (clearedMatrix ((rawChart es eb p).map (eval x)))) := by
    apply hg.mono
    intro x hx
    rw [rawChart_map]
    exact ⟨hx.1,raw_cleared_exclusive es eb _ hx.1⟩
  have hh := common_differential (rawChart es eb p) hv (fun j => by
    obtain ⟨v,J,hJ,hr⟩ := hw j
    obtain ⟨x,hx⟩ := input_free v
    refine ⟨x,J,?_⟩
    rw [rawChart_map,show ChartInputs.map p (eval x)=v from hx]
    exact ⟨hJ,hr⟩)
  obtain ⟨x,hx,J,hJ,hS⟩ := (hg.and hh).nonempty
  rw [rawChart_map] at hJ hS
  exact ⟨_,J,hx,hJ,hS⟩

#print axioms generic_chart_good
#print axioms projective_common_chart
end
end RectangularH3.Projective
