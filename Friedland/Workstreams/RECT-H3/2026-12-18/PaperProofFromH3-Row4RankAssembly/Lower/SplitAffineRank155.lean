import SplitAffine155

namespace RectangularH3.SmallWide.SplitReverse153
open Matrix Module Submodule
open scoped Matrix
noncomputable section

/-- The raw-affine owner update preserves a full next quotient and adds
the exact prescribed rank to each already-filled receiver seat. -/
theorem reverse_affine_slot_rank
    {F M U I K T G : Type*} [Field F] [Infinite F]
    [Fintype M] [Fintype U] [Fintype I] [Fintype K] [Fintype G]
    {J : G → Type*} [∀ g,Fintype (J g)]
    (A : Matrix T M F) (B : Matrix K M F) (H : Matrix M U F)
    (hAH : A*H=0) (hBH : Function.Surjective (B*H).mulVec)
    (Y₀ : Matrix M I F) (hY₀ : Function.Injective Y₀.mulVec)
    (onto : Matrix K I F) (honto : Function.Surjective onto.mulVec)
    (S : G → Submodule F (K→F)) (C₀ : ∀ g,Matrix I (J g) F)
    (hC : ∀ g,Function.Injective (C₀ g).mulVec)
    (hsize : ∀ g,finrank F (S g)+Fintype.card (J g)≤Fintype.card K) :
    ∃ Z : Matrix U I F, let Y := Y₀+H*Z
      A*Y=A*Y₀ ∧ Function.Injective Y.mulVec ∧
      Function.Surjective (B*Y).mulVec ∧ ∀ g,
      finrank F (S g ⊔ ((B*Y)*C₀ g).mulVecLin.range : Submodule F (K→F)) =
        finrank F (S g)+Fintype.card (J g) := by
  classical
  let Q (g : G) := Fin (finrank F ((K→F) ⧸ S g))
  have hcard (g : G) : Fintype.card (J g) ≤ Fintype.card (Q g) := by
    have h := (S g).finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    have hh := hsize g
    simp only [Q,Fintype.card_fin]
    omega
  let e (g : G) : J g ↪ Q g := Classical.choice (Function.Embedding.nonempty_of_card_le (hcard g))
  let E (g : G) : ((K→F) ⧸ S g) ≃ₗ[F] (Q g→F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let L g := (pickCoords (e g)).comp ((E g).toLinearMap.comp (S g).mkQ)
  let R g := LinearMap.toMatrix' (L g)
  have hR (g : G) : Function.Surjective (R g).mulVec := by
    have h := (pickCoords_onto (F:=F) (e g)).comp ((E g).surjective.comp (S g).mkQ_surjective)
    intro v
    obtain ⟨u,hu⟩ := h v
    exact ⟨u,(LinearMap.toMatrix'_mulVec (L g) u).trans hu⟩
  obtain ⟨Z,hA,hY,hB,hRk⟩ := reverse_affine_slot_step A B H hAH hBH Y₀ hY₀ onto honto R C₀ hR hC
  let Y := Y₀+H*Z
  refine ⟨Z,hA,hY,hB,fun g => ?_⟩
  let f := ((B*Y)*C₀ g).mulVecLin
  have hf : Function.Injective ((S g).mkQ.comp f) := by
    intro x y hxy
    apply hRk g
    change (R g*(B*Y)*C₀ g).mulVec x=(R g*(B*Y)*C₀ g).mulVec y
    rw [Matrix.mul_assoc (R g) (B*Y) (C₀ g),
      ← Matrix.mulVec_mulVec x (R g) ((B*Y)*C₀ g),
      ← Matrix.mulVec_mulVec y (R g) ((B*Y)*C₀ g)]
    change (R g).mulVec (f x) = (R g).mulVec (f y)
    simp only [R,LinearMap.toMatrix'_mulVec]
    exact congrArg ((pickCoords (F:=F) (e g)) ∘ E g) hxy
  rw [add_slot_rank (S g) f hf,Module.finrank_fintype_fun_eq_card]

#print axioms reverse_affine_slot_rank
end
end RectangularH3.SmallWide.SplitReverse153
