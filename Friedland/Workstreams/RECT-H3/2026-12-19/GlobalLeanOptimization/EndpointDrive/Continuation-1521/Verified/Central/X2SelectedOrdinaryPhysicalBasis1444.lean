import X2SamePairCotypeTop1444

namespace RectangularH3.X2
open Module Submodule LinearMap
variable {k H B E I : Type*} [Field k] [Infinite k]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [Fintype B] [Fintype E] [Fintype I]

/-- The chosen K literal basic slots of an ordinary owner project to
the actual receiver basis. Keep the original two preimages W and N by
choosing the two incident ambient planes after the owner's frame.
Unlike the exceptional-owner witness, P does not constrain a prescribed
outgoing kernel; this is the non-adjacent receiver of §8.51. -/
theorem selected_ordinary_physical_basis1444
    (U : Submodule k H) (P : H →ₗ[k] (I→k))
    (hP : Function.Surjective (P.comp U.subtype))
    (hdim : finrank k U = finrank k (B⊕E→k))
    (l : I ↪ B)
    (W N : Submodule k (B⊕E→k)) (dNext dOut : ℕ)
    (hW : finrank k W ≤ dNext) (hN : finrank k N ≤ dOut)
    (hNextDim : finrank k H + finrank k W = finrank k U + dNext)
    (hOutDim : finrank k H + finrank k N = finrank k U + dOut) :
    ∃ (Ψ : (B⊕E→k) ≃ₗ[k] U) (Next Out : Submodule k H),
      let J := U.subtype.comp Ψ.toLinearMap
      U ⊔ Next = ⊤ ∧ U ⊔ Out = ⊤ ∧
      (Next.mkQ.comp J).ker = W ∧ (Out.mkQ.comp J).ker = N ∧
      ∀ i : I, P (J (Pi.basisFun k (B⊕E) (.inl (l i)))) = Pi.basisFun k I i := by
  classical
  let Y : (B⊕E→k) →ₗ[k] (I→k) :=
    { toFun := fun x i => x (.inl (l i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hY : Function.Surjective Y := by
    intro x
    let z : B⊕E→k := fun j => if h : ∃ i : I, j = .inl (l i) then x h.choose else 0
    refine ⟨z,?_⟩
    funext i
    have h : ∃ i' : I, Sum.inl (l i) = (Sum.inl (l i') : B⊕E) := ⟨i,rfl⟩
    change z (.inl (l i)) = x i
    unfold z
    rw [dif_pos h]
    exact congrArg x (l.injective (Sum.inl.inj h.choose_spec)).symm
  have hNext : finrank k U + (dNext-finrank k W) ≤ finrank k H := by omega
  have hOut : finrank k U + (dOut-finrank k N) ≤ finrank k H := by omega
  obtain ⟨Ψ,Next,Out,hΨ,hNd,hOd,_,_,hNk,hOk⟩ :=
    same_actual_Y_and_owner_intersections_0245 U P Y W N dNext dOut
      hY hP hdim hW hN hNext hOut
  let J := U.subtype.comp Ψ.toLinearMap
  have hj : Function.Injective J := Subtype.val_injective.comp Ψ.injective
  have hr : LinearMap.range J = U := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (Ψ a).2
    · intro hx
      obtain ⟨a,ha⟩ := Ψ.surjective ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val ha⟩
  refine ⟨Ψ,Next,Out,
    same_owner_cotype_top_of_exact_dim1444 U Next J hj hr W hNk (by rwa [hNd]),
    same_owner_cotype_top_of_exact_dim1444 U Out J hj hr N hOk (by rwa [hOd]),
    hNk,hOk,?_⟩
  intro i
  change (P.comp J) (Pi.basisFun k (B⊕E) (.inl (l i))) = _
  rw [show P.comp J=Y from hΨ]
  funext j
  change (Pi.basisFun k (B⊕E) (.inl (l i))) (.inl (l j)) = (Pi.basisFun k I i) j
  simp [Pi.basisFun_apply,Pi.single_apply,l.injective.eq_iff]

#print axioms selected_ordinary_physical_basis1444
end RectangularH3.X2
