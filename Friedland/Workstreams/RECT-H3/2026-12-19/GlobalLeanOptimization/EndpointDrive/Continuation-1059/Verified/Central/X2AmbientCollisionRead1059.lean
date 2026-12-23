import X2PaperAmbientReceiver0225
namespace RectangularH3.X2
open Module Submodule LinearMap Matrix MvPolynomial RectangularH3.EarlyTransport46
variable {K : Type*} [Field K]

/-- At a collision the five original owner planes determine all six
named occurrences. The repeated receiver-out label reads precisely the
existing owner's coefficient matrix, never a fresh independent plane. -/
theorem x2_ambient_collision_read1059 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (idx : Fin 5 ↪ Fin a) (t : Fin 5)
    (hNext : idx 4=finRotate a (idx 3))
    (hOut : idx t=(G.trans (finRotate a)) (idx 3))
    (X : Fin 5→Submodule K (Fin b→K))
    (hSpan : X 4⊔X 3=⊤) (hGO : X t⊔X 3=⊤)
    (hDis : Disjoint (X 3⊓X 4) (X 3⊓X t)) :
    let M := balancedOwner100 a R
    let d := fun g => M g+M (finRotate a g)-b
    let out := G.trans (finRotate a)
    (∀ u,2≤d u) → (∀ u,d u<b-M (out u)) →
    (∀ u,finrank K (X u)=M (idx u)) →
    ∃ x : (Σ u : Fin a,Fin b×Fin (M u))→K,
      let U (u : Fin a) := ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range
      (∀ s,U (idx s)=X s) ∧ U (finRotate a (idx 3))⊔U (idx 3)=⊤ ∧
      U (out (idx 3))=X t ∧ U (out (idx 3))⊔U (idx 3)=⊤ ∧
      Disjoint (U (idx 3)⊓U (finRotate a (idx 3))) (U (idx 3)⊓U (out (idx 3))) := by
  classical
  intro M d out hD hDout hX
  obtain ⟨hM,_,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  let Xall (u : Fin a) : Submodule K (Fin b→K) :=
    if hu : u∈Set.range idx then X hu.choose else
      span K (Set.range (fun l : Fin (M u) =>
        Pi.basisFun K (Fin b) (Fin.castLE (hM u) l)))
  have hXa (u : Fin a) : finrank K (Xall u)=M u := by
    unfold Xall
    by_cases hu : u∈Set.range idx
    · rw [dif_pos hu,hX,hu.choose_spec]
    · rw [dif_neg hu]
      exact (finrank_span_eq_card
        ((Pi.basisFun K (Fin b)).linearIndependent.comp _ (Fin.castLE_injective (hM u)))).trans
        (Fintype.card_fin _)
  obtain ⟨x,hx₁⟩ := x2_ambient_literal_read0225 Xall hXa
  let U := fun u => ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range
  have hx (u : Fin 5) : U (idx u)=X u := by
    change ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (idx u)).map (eval x)).mulVecLin.range=X u
    rw [hx₁]
    have hu : idx u∈Set.range idx := ⟨u,rfl⟩
    unfold Xall
    rw [dif_pos hu,idx.injective hu.choose_spec]
  refine ⟨x,hx,?_,?_,?_,?_⟩
  · change U (finRotate a (idx 3))⊔U (idx 3)=⊤
    rw [←hNext,hx,hx]
    exact hSpan
  · change U (out (idx 3))=X t
    rw [←hOut,hx]
  · change U (out (idx 3))⊔U (idx 3)=⊤
    rw [←hOut,hx,hx]
    exact hGO
  · change Disjoint (U (idx 3)⊓U (finRotate a (idx 3))) (U (idx 3)⊓U (out (idx 3)))
    rw [←hNext,←hOut,hx,hx,hx]
    exact hDis
#print axioms x2_ambient_collision_read1059
end RectangularH3.X2
