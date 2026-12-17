import OuterNearReceiverProbe58

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Module
variable {F O R J K : Type} [Field F]
    [Fintype O] [Fintype R] [Fintype J] [Fintype K]

omit [Fintype O] [Fintype R] in
/-- The columns of P lie in the actual owner annihilator. If they span
it, this tests the entire quotient response, not an artificial enlargement. -/
theorem corrected_onto_iff_on_frame
    (A : Matrix O J F) (B : Matrix R J F) (P : Matrix J K F)
    (hAP : A*P=0) (spanP : ∀ x, A.mulVec x=0 → ∃ v, P.mulVec v=x) :
    (∀ y, ∃ x, A.mulVec x=0 ∧ B.mulVec x=y) ↔
      Function.Surjective (B*P).mulVec := by
  constructor
  · intro h y
    obtain ⟨x,hx,hy⟩ := h y
    obtain ⟨v,hv⟩ := spanP x hx
    refine ⟨v,?_⟩
    rw [← Matrix.mulVec_mulVec,hv,hy]
  · intro h y
    obtain ⟨v,hv⟩ := h y
    refine ⟨P.mulVec v, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec,hAP,Matrix.zero_mulVec]
    · rw [Matrix.mulVec_mulVec,hv]

/-- Local coefficient kernel test on one shared frame. Surjectivity
does not require its columns to be independent or a square rank test. -/
theorem corrected_onto_of_no_relation
    (A A1 : Matrix O J F) (D : Matrix R J F) (u : Matrix R O F)
    (P : Matrix J K F) (hAP : A*P=0)
    (test : ∀ w : R → F, Matrix.vecMul w ((D-u*A1)*P)=0 → w=0) :
    ∀ y : R → F, ∃ x : J → F,
      A.mulVec x=0 ∧ (D-u*A1).mulVec x=y := by
  let B := (D-u*A1)*P
  have inj : Function.Injective (fun w => Matrix.vecMul w B) := by
    intro a b hab
    change a ᵥ* B = b ᵥ* B at hab
    have hz : Matrix.vecMul (a-b) B=0 := by
      rw [Matrix.sub_vecMul,hab,sub_self]
    exact sub_eq_zero.mp (test (a-b) hz)
  have lin : LinearIndependent F B.row := Matrix.vecMul_injective_iff.mp inj
  have surj : Function.Surjective B.mulVec := by
    change Function.Surjective B.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank,lin.rank_matrix,Module.finrank_pi]
  intro y
  obtain ⟨v,hv⟩ := surj y
  refine ⟨P.mulVec v,?_,?_⟩
  · rw [Matrix.mulVec_mulVec,hAP,Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec]
    exact hv

#print axioms corrected_onto_of_no_relation
end RectangularH3.PaperOuter44.Receiver
