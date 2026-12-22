import X2CotypeFixedSourceCompletion1616
import X2CotypeOwnerAssignment1444

namespace RectangularH3.X2
open Matrix Module

variable {K B T A D U E : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype A] [Fintype D] [Fintype U] [Fintype E] [IsEmpty D]
local notation "F" => (B ⊕ T)

omit [Fintype D] [Fintype U] [Fintype E] in
/-- Zero remainder has an actual empty marked (W') block. Its adapted
source does not depend on a choice of an original extra label: the
existing anchor value can be used throughout that empty block. -/
theorem x2_starless_source_diag_irrelevant2253
    (WB : Matrix B A K) (WP : Matrix A D K) (d d' : F → K)
    (RO : Matrix F U K) (RR : Matrix F E K) :
    cotypeFullOutSource1444 (cotypeBasicLift1444 WB) WP d RO RR =
    cotypeFullOutSource1444 (cotypeBasicLift1444 WB) WP d' RO RR := by
  ext i j
  rcases j with (j|((j|j)|j))
  · rfl
  · exact isEmptyElim j
  · rfl
  · rfl

/-- Complete the actual zero-remainder source in the exact outgoing
kernel, with no element of the extra-site type. The retained W columns
and the chosen original permutation e are unchanged. -/
theorem x2_cotype_starless_source2253
    (WB : Matrix B A K) (WP : Matrix A D K)
    (d : F → K) (W O : Submodule K (F → K))
    (hw : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col)
    (hW : ∀ j,(cotypeBasicLift1444 (T:=T) WB).col j ∈ W)
    (hDis : Disjoint W O) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (hOut : Fintype.card D + Fintype.card U = finrank K O) :
    ∃ (RO : Matrix F U K) (RR : Matrix F E K),
      let S := (cotypeFullOutSource1444 (cotypeBasicLift1444 WB) WP d RO RR).submatrix id e
      S.det ≠ 0 ∧
      (∀ j : A,S.col (e.symm (.inl j)) ∈ W) ∧
      (∀ j : D ⊕ U,S.col (e.symm (.inr (.inl j))) ∈ O) := by
  let WB₀ := cotypeBasicLift1444 (T:=T) WB
  have hEmpty : LinearIndependent K ((diagonal d) * (WB₀ * WP)).col :=
    linearIndependent_empty_type
  obtain ⟨RO,RR,hS,hR⟩ :=
    x2_cotype_fixed_source_completion1616 WB₀ WP d W O hW
      (fun j => isEmptyElim j) hw hEmpty hDis e hOut
  let S₀ := cotypeFullOutSource1444 WB₀ WP d RO RR
  have hCol (j : A ⊕ (D ⊕ U) ⊕ E) : (S₀.submatrix id e).col (e.symm j) = S₀.col j :=
    funext fun f => congrArg (S₀ f) (e.apply_symm_apply j)
  refine ⟨RO,RR,hS,fun j => (hCol (.inl j)).symm ▸ hW j,?_⟩
  intro j
  rw [hCol]
  cases j with
  | inl j => exact isEmptyElim j
  | inr j => exact hR j

#print axioms x2_starless_source_diag_irrelevant2253
#print axioms x2_cotype_starless_source2253
end RectangularH3.X2
