import BoundaryRankOnePairs141

/-! Exact local rank witnesses for the 3D block of BOUNDARY, including
fixed own lines and the extra pair. These keep the original first and
second vectors in their own spaces; chosen quotient marks are lifted. -/
namespace RectangularH3.OddBoundary141
open Submodule Module

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

/-- Concrete rank-one pair tests attaining full scalar rank in any
finite-dimensional coordinate chart. -/
theorem pair_eval_exist_in_spaces {p : ℕ}
    (h : p≤finrank ℂ A*finrank ℂ B) :
    ∃ x : Fin p→A, ∃ y : Fin p→B, Function.Surjective (pairEval x y) := by
  obtain ⟨x,y,hxy⟩ := coordinate_pair_eval_surjective h
  let E := (Module.finBasis ℂ A).equivFun
  let G := (Module.finBasis ℂ B).equivFun
  refine ⟨fun i => E.symm (x i),fun i => G.symm (y i),?_⟩
  intro target
  obtain ⟨F,hF⟩ := hxy target
  refine ⟨F.compl₁₂ E.toLinearMap G.toLinearMap,?_⟩
  funext i
  change F (E (E.symm (x i))) (G (G.symm (y i)))=target i
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact congrFun hF i

/-- Arbitrary other scalar marks can attain maximal rank *after fixing*
the exact own first and second lines. The lifted original marks—not
new unrestricted surrogate quotient rows—supply the witness. -/
theorem fixed_own_pair_rank {a : A} {b : B} (ha : a≠0) (hb : b≠0) {p : ℕ}
    (h : p≤(finrank ℂ A-1)*(finrank ℂ B-1)) :
    ∃ x : Fin p→A, ∃ y : Fin p→B,
      let E := (pairEval x y).domRestrict (OwnBoth a b)
      Function.Surjective E ∧ finrank ℂ E.ker=(finrank ℂ A-1)*(finrank ℂ B-1)-p := by
  have hq : p≤finrank ℂ (A ⧸ ℂ ∙ a)*finrank ℂ (B ⧸ ℂ ∙ b) := by
    rwa [Submodule.finrank_quotient,Submodule.finrank_quotient,finrank_span_singleton ha,finrank_span_singleton hb]
  obtain ⟨qx,qy,hqxy⟩ := pair_eval_exist_in_spaces hq
  choose x hx using fun i => (ℂ ∙ a : Submodule ℂ A).mkQ_surjective (qx i)
  choose y hy using fun i => (ℂ ∙ b : Submodule ℂ B).mkQ_surjective (qy i)
  let E := (pairEval x y).domRestrict (OwnBoth a b)
  have hE : Function.Surjective E := by
    intro target
    obtain ⟨F,hF⟩ := hqxy target
    refine ⟨ownBothQuotientEquiv a b F,?_⟩
    funext i
    change pairEval x y (ownBothQuotientEquiv a b F).val i=target i
    rw [ownQuotient_pair_eval,pairEval_apply,hx,hy]
    exact congrFun hF i
  have hdim := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥(OwnBoth a b)) E
  rw [LinearMap.range_eq_top.mpr hE,finrank_top,Module.finrank_pi_fintype,ownBoth_finrank ha hb] at hdim
  simp at hdim
  have heq : finrank ℂ E.ker = (finrank ℂ A-1)*(finrank ℂ B-1)-p := by omega
  exact ⟨x,y,hE,heq⟩

/-- Unmarked 3D BOUNDARY column with or without the extra pair. -/
theorem residualW_local_witness {u eps : ℕ} (he : eps≤1)
    (hdA : finrank ℂ A=2*u+1) (hdB : finrank ℂ B=3) :
    ∃ x : Fin (3*u+1+eps)→A, ∃ y : Fin (3*u+1+eps)→B,
      Function.Surjective (pairEval x y) ∧ finrank ℂ (pairEval x y).ker=3*u+2-eps := by
  obtain ⟨x,y,h⟩ := pair_eval_exist_in_spaces (p:=3*u+1+eps)
    (A:=A) (B:=B) (by rw [hdA,hdB]; omega)
  refine ⟨x,y,h,?_⟩
  have hr := residual_finrank_of_surj x y h
  rw [hr,hdA,hdB,Fintype.card_fin]
  omega

/-- Marked 3D BOUNDARY column with or without the extra pair, freezing
both own marks. Its exact residual dimension is u−eps. -/
theorem residualH_local_witness {u eps : ℕ} (he : eps≤1) (hu : 2≤u)
    (hdA : finrank ℂ A=2*u+1) (hdB : finrank ℂ B=3) {a : A} {b : B} (ha : a≠0) (hb : b≠0) :
    ∃ x : Fin (3*u+eps)→A, ∃ y : Fin (3*u+eps)→B,
      let E := (pairEval x y).domRestrict (OwnBoth a b)
      Function.Surjective E ∧ finrank ℂ E.ker=u-eps := by
  obtain ⟨x,y,heval,hdim⟩ := fixed_own_pair_rank ha hb (p:=3*u+eps) (by
    rw [hdA,hdB,show 3-1=2 by decide]; omega)
  refine ⟨x,y,heval,?_⟩
  rw [hdim,hdA,hdB,show 3-1=2 by decide]
  omega

#print axioms pair_eval_exist_in_spaces
#print axioms fixed_own_pair_rank
#print axioms residualW_local_witness
#print axioms residualH_local_witness
end RectangularH3.OddBoundary141
