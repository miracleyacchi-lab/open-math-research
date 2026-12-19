import CoreFanFoldedActualLocal513

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

/-- For a fixed outside test label, a spanning outside family supplies
exactly the width-many independent projected selected labels. The
statement makes no simultaneous-independence claim across test labels. -/
theorem folded_selected_local516 {V W : Type*} {I : Type} [Finite I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) (Z : Submodule ℂ V) (F : I → V) (j : I)
    (h : Submodule.span ℂ (Set.range (fun i : {i : I // i≠j} => A (F i.val)))=Z.map A) :
    ∃ (K : Type) (u : K ↪ {i : I // i≠j}),
      Nat.card K = finrank ℂ (Z.map A) ∧
      LinearIndependent ℂ (fun i => A (F (u i).val)) ∧
      Submodule.span ℂ (Set.range (fun i => A (F (u i).val))) = Z.map A := by
  classical
  obtain ⟨K,u,hu,hSpan,hLin⟩ :=
    exists_linearIndependent' (K:=ℂ) (fun i : {i : I // i≠j} => A (F i.val))
  let _ : Finite K := Finite.of_injective u hu
  let _ : Fintype K := Fintype.ofFinite K
  refine ⟨K,⟨u,hu⟩,?_,hLin,hSpan.trans h⟩
  rw [← h,← hSpan,finrank_span_eq_card hLin,Nat.card_eq_fintype_card]

#print axioms folded_selected_local516
end
end RectangularH3.FortyEight.SmallWide
