import HigherActualSlotHitJoins1703Thin1419
import HigherActualOwnerNormalization1703Thin1352
import HigherActualJoinedQuotientOnto1552Thin1419
import HigherRawRetainedChartGuard1353

namespace RectangularH3.LowDeficit
open Module Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- Direct physical consumer of the nonzero fibre of the HIGHER §3
selected core. It extends this core, keeps the marked owner rows,
and returns the normalized joined quotient with the same nonzero record. -/
theorem higher_actual_core_fibre_normalized1732
    {I J K : Type} [Fintype I] [DecidableEq I]
    {n k B E : ℕ} (hn : 0 < n) {m : Fin n → ℕ}
    (F : I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (own : Fin 3 → I)
    (core : Basis K ℂ (LinearMap.ker (higherRowSum F)))
    (hCore : ∀ j, ∃ (x : I → ℂ) (u : Fin B → ℂ), (core j).val = thirdPureRow x u)
    (hOnto : Function.Surjective (higherRowSum F))
    (base : (Σ s, Fin (m s)) → I → ℂ) (sy : (Σ s, Fin (m s)) → Fin k → ℂ)
    (scalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ ((I ⊕ Fin n) → Fin k → ℂ))
    (mark : Fin k ↪ I) [Fintype J] [DecidableEq (Fin k ⊕ J)]
    (e : Fin k ⊕ J ≃ I ⊕ Fin n)
    (he : ∀ i, e (.inl i) = .inl (mark i))
    (hM : ∀ j, scalar (.inl j) =
      thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1))
    (hB : ∀ q : Σ s, Fin (m s), scalar (.inr q) =
      thirdPureRow (Pi.single (.inr q.1) 1 + Sum.elim (base q) (fun _ => 0)) (sy q))
    (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B)
    (hF : Function.Surjective
      (of fun i t => F (own t.1) (Pi.single t.2 1) i : Matrix (Fin E) (Fin 3 × Fin B) ℂ).mulVec)
    (P : MvPolynomial (HigherCellAtom (Fin k) J (Fin B) E) ℂ)
    (g : Fin k → (Fin B → ℂ) ≃ₗ[ℂ] (Fin B → ℂ))
    (R : MvPolynomial (HigherScalarCell1600 (Fin k) J E) ℂ)
    (hR : R ≠ 0)
    (hFibre : ∀ s, eval s R = eval (fun (q,t) => match q with
      | .inl (i,j) => F (mark i) (g i (Pi.single j 1)) t
      | .inr v => s (v,t)) P) :
    ∃ (G : Fin k ⊕ J → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
      (C : Fin k ⊕ J → (Fin k → ℂ) →ₗ[ℂ] (Fin E → ℂ)),
      Function.Surjective (higher_t0_quotient G C) ∧
      (eval (fun (q,t) => match q with
        | .inl (i,j) => G (.inl i) (g i (Pi.single j 1)) t
        | .inr (.inl (i,j)) => C (.inr i) (Pi.single j 1) t
        | .inr (.inr l) => C (.inl l.val.1) (Pi.single l.val.2 1) t) P ≠ 0) ∧
      ∃ (K' : Type) (B' : Basis K' ℂ (LinearMap.ker (higher_t0_quotient G C)))
        (emb : Fin k ↪ K'),
        (∀ j, (B' (emb j)).val =
          (0,thirdPureRow (Pi.single (.inl j) 1) (Pi.single j 1))) ∧
        ∀ t, ∃ (x : Fin k ⊕ J → ℂ) (u : Fin B → ℂ) (y : Fin k → ℂ),
          (B' t).val = (thirdPureRow x u,thirdPureRow x y) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨s,hs⟩ : ∃ s, eval s R ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.funext fun s => (h s).trans (map_zero _).symm)
  let other : J ↪ I ⊕ Fin n := (⟨Sum.inr,Sum.inr_injective⟩ : J ↪ Fin k ⊕ J).trans e.toEmbedding
  have hSep (i : J) (j : Fin k) : other i ≠ .inl (mark j) := by
    rw [← he j]
    intro ht
    have hz : (Sum.inr i : Fin k ⊕ J) = Sum.inl j := e.injective ht
    cases hz
  obtain ⟨G,C,hG,hHit,K',B',emb,hMarks,hPure⟩ :=
    higher_actual_slot_hit_joins1703 hn F own core hCore base sy scalar mark other hSep
      hM hB slot hF R s hs
  have hGonto := higher_actual_joined_quotient_onto1552 F G C hG hOnto
  let marks : Fin k ↪ I ⊕ Fin n := mark.trans ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨hQonto,Bn,hMn,hPn⟩ := higher_actual_normalized_owner_basis1703 marks e he G C
    hGonto B' emb (fun j => Pi.single j 1) hMarks hPure
  let scalarEval : HigherScalarCell1600 (Fin k) J E → ℂ := fun (q,t) =>
    match q with
    | .inl (i,j) => C (other i) (Pi.single j 1) t
    | .inr l => C (.inl (mark l.val.1)) (Pi.single l.val.2 1) t
  have hScalar : eval scalarEval R ≠ 0 := hHit
  have hChosen := ne_of_eq_of_ne (hFibre scalarEval).symm hScalar
  have hRawHit : eval (fun (q,t) => match q with
      | .inl (i,j) => (G ∘ e) (.inl i) (g i (Pi.single j 1)) t
      | .inr (.inl (i,j)) => (C ∘ e) (.inr i) (Pi.single j 1) t
      | .inr (.inr l) => (C ∘ e) (.inl l.val.1) (Pi.single l.val.2 1) t) P ≠ 0 := by
    apply ne_of_eq_of_ne _ hChosen
    apply congrArg (fun f => eval f P)
    funext q
    rcases q with ⟨⟨i,j⟩ | (⟨i,j⟩ | l),t⟩
    · simp only [Function.comp_apply,he,hG]
    · rfl
    · simp only [Function.comp_apply,he,scalarEval]
  exact ⟨G ∘ e,C ∘ e,hQonto,hRawHit,K',Bn,emb,hMn,hPn⟩

#print axioms higher_actual_core_fibre_normalized1732
end RectangularH3.LowDeficit
