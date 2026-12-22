import X2PaperSameReceiverBanks2159
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.X2
open Module Submodule LinearMap Matrix MvPolynomial RectangularH3.EarlyTransport46

universe u v

/-- The literal original coordinate entry X ⟨g,i,j⟩, independent of the
rank tests on these entries. Definitionally the same polynomial as in
cotypeOwnerRaw1352, with no dependency on the former rank-test module. -/
noncomputable def x2LiteralOwnerMatrix0225 {K : Type u} [Field K]
    {G : Type v} {b : ℕ} {m : G → ℕ} (g : G) :
    Matrix (Fin b) (Fin (m g)) (MvPolynomial (Σ u : G, Fin b × Fin (m u)) K) :=
  Matrix.of fun i j => X ⟨g,i,j⟩

/-- Evaluation of actual selected owner banks uses only the original
coefficient table, basis coordinates, and polynomial variable evaluation.
No pivot, generic-open or physical (77) rank-test theorem is imported. -/
theorem x2_ambient_literal_read0225 {K : Type u} {G : Type v} [Field K]
    {b : ℕ} {m : G → ℕ} (U : G → Submodule K (Fin b → K))
    (hU : ∀u,finrank K (U u)=m u) :
    ∃ x : (Σ u : G, Fin b × Fin (m u)) → K,
      ∀ u, ((x2LiteralOwnerMatrix0225 u).map (eval x)).mulVecLin.range=U u := by
  classical
  let E (u : G) : (Fin (m u) → K) ≃ₗ[K] U u :=
    LinearEquiv.ofFinrankEq _ _ ((Module.finrank_fintype_fun_eq_card K).trans
      ((Fintype.card_fin (m u)).trans (hU u).symm))
  let L (u : G) := (U u).subtype.comp (E u).toLinearMap
  let x : (Σ u : G, Fin b × Fin (m u)) → K := fun q => (L q.1).toMatrix' q.2.1 q.2.2
  refine ⟨x,fun u => ?_⟩
  have hMap : (x2LiteralOwnerMatrix0225 u).map (eval x) = (L u).toMatrix' := by
    ext i j
    change (eval x) (X (⟨u,i,j⟩ : Σ g : G, Fin b × Fin (m g))) = x ⟨u,i,j⟩
    exact eval_X _
  have hL : (L u).toMatrix'.mulVecLin = L u := by
    apply LinearMap.ext
    intro v
    exact LinearMap.toMatrix'_mulVec (L u) v
  rw [hMap,hL]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact (E u v).property
  · intro hy
    obtain ⟨v,hv⟩ := (E u).surjective ⟨y,hy⟩
    exact ⟨v,congrArg Subtype.val hv⟩

variable {K : Type} [Field K]

/-- At the original five physical planes, install fresh g.Out and its
pairwise actual intersections in the same ambient coefficients. -/
theorem x2_paper_ambient_receiver0225 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hNext : idx 4=finRotate a (idx 3))
    (hOut : idx 5=(G.trans (finRotate a)) (idx 3))
    (X : Fin 5→Submodule K (Fin b→K))
    (hSpan : X 4 ⊔ X 3=⊤) :
    let M := balancedOwner100 a R
    let d := fun g=>M g+M (finRotate a g)-b
    let out := G.trans (finRotate a)
    let _g := idx 3
    (∀ u,2≤d u) → (∀ u,d u<b-M (out u)) →
    (∀ u : Fin 5,finrank K (X u)=M (idx u.castSucc)) →
    ∃ (x : (Σ u : Fin a, Fin b × Fin (M u))→K) (GO : Submodule K (Fin b→K)),
      (∀ u : Fin 5,((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u.castSucc)).map (eval x)).mulVecLin.range=X u) ∧
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx 5)).map (eval x)).mulVecLin.range=GO ∧
      GO⊔X 3=⊤ ∧ finrank K GO=M (idx 5) ∧
      Disjoint (X 3⊓X 4) (X 3⊓GO) := by
  classical
  intro M d out g hD hDout hX
  have hg : finrank K (X 3)=M g := hX 3
  have hGN : finrank K (X 4)=M (finRotate a g) := by
    have h := hX 4
    change finrank K (X 4)=M (idx 4) at h
    rwa [hNext] at h
  obtain ⟨GO,hGO,hDGO,hGNdim,hGOdim,hDis⟩ :=
    x2_paper_same_receiver_banks2159 ha G g (X 3) (X 4) hSpan hD hDout hg hGN
  let X₆ : Fin 6→Submodule K (Fin b→K) := Fin.lastCases GO X
  have hX₆cast (i : Fin 5) : X₆ i.castSucc=X i := by
    change Fin.lastCases GO X i.castSucc=X i
    exact Fin.lastCases_castSucc i
  have hX₆last : X₆ (Fin.last 5)=GO := by
    change Fin.lastCases GO X (Fin.last 5)=GO
    exact Fin.lastCases_last
  have hX₆ (u : Fin 6) : finrank K (X₆ u)=M (idx u) := by
    refine Fin.lastCases ?_ (fun i=>?_) u
    · change finrank K GO=M (idx 5)
      rw [hOut]
      exact hDGO
    · rw [hX₆cast]
      exact hX i
  obtain ⟨hM,_,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  let Xall (u : Fin a) : Submodule K (Fin b→K) :=
    if hu : u∈Set.range idx then X₆ hu.choose else
      Submodule.span K (Set.range (fun l : Fin (M u) =>
        Pi.basisFun K (Fin b) (Fin.castLE (hM u) l)))
  have hXa (u : Fin a) : finrank K (Xall u)=M u := by
    unfold Xall
    by_cases hu : u∈Set.range idx
    · rw [dif_pos hu,hX₆,hu.choose_spec]
    · rw [dif_neg hu]
      exact (finrank_span_eq_card
        ((Pi.basisFun K (Fin b)).linearIndependent.comp _ (Fin.castLE_injective (hM u)))).trans
        (Fintype.card_fin _)
  obtain ⟨x,hx₁⟩ := x2_ambient_literal_read0225 Xall hXa
  have hx (u : Fin 6) :
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u)).map (eval x)).mulVecLin.range=X₆ u := by
    rw [hx₁]
    have hu : idx u∈Set.range idx := ⟨u,rfl⟩
    unfold Xall
    rw [dif_pos hu,idx.injective hu.choose_spec]
  have hx' (u : Fin 5) :
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u.castSucc)).map (eval x)).mulVecLin.range=X u := by
    exact (hx u.castSucc).trans (hX₆cast u)
  refine ⟨x,GO,hx',?_,hGO,?_,hDis⟩
  · exact (hx (Fin.last 5)).trans hX₆last
  · rw [hOut]
    exact hDGO

#print axioms x2_ambient_literal_read0225
#print axioms x2_paper_ambient_receiver0225
end RectangularH3.X2
