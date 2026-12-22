import HigherActualCanonicalScalar1552Light1828Relink1328
import HigherActualSlotFibres1552Light1828

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- The canonical scalar basis and the originally assigned physical
three-slots have the very same dependent indices required by
higher_t0_obstruction_hit. The fibres do not replace the assignments. -/
theorem higher_actual_scalar_slot_index1624
    {a p k T B : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (hT : T ≤ B/3) (mark : Fin k ↪ Fin (p+1)) :
    let S := Fin (a-(p+1))
    let A := Fin (p+1) ⊕ S
    let J := (Fin p × Fin k) ⊕ (S × Fin k)
    let y : J → Fin k := Sum.elim Prod.snd Prod.snd
    let x₀ : J → A → ℂ := Sum.elim
      (fun (r,y) => Pi.single (.inl ((mark y).succAbove r)) (1:ℂ)) (fun _ => 0)
    let aSlot := higherT0PhysicalSlot1331 hp hk cap
    ∃ (m : S → ℕ) (re : (Σ s, Fin (m s)) ≃ J)
      (Bscalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ (A → Fin k → ℂ))
      (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B),
      (∀ j, Bscalar (.inl j) = thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1)) ∧
      (∀ r : Σ s, Fin (m s),
        (aSlot (re r)).1 = r.1 ∧ Bscalar (.inr r) =
          thirdPureRow ((Pi.single (.inr r.1) (1:ℂ) : A → ℂ) + x₀ (re r))
            (Pi.single (y (re r)) 1)) ∧
      ∀ s t h, slot s (t,h) =
        higher_t0_slot_three_physical_coordinates1331 hT ((aSlot (re ⟨s,t⟩)).2,h) := by
  classical
  dsimp only
  let S := Fin (a-(p+1))
  let J := (Fin p × Fin k) ⊕ (S × Fin k)
  let sp : J → S := fun j => (higherT0PhysicalSlot1331 hp hk cap j).1
  let V (s : S) := {j : J // sp j = s}
  let m (s : S) := Fintype.card (V s)
  let fiber (s : S) : Fin (m s) ≃ V s := (Fintype.equivFin (V s)).symm
  let re : (Σ s, Fin (m s)) ≃ J :=
    (Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv sp)
  let slot (s : S) : Fin (m s) × Fin 3 ↪ Fin B :=
    (Function.Embedding.prodMap (fiber s).toEmbedding (Function.Embedding.refl _)).trans
      (higher_actual_slot_fibres1552 hp hk cap hT s)
  obtain ⟨Bscalar,hM,hJ⟩ := higher_actual_canonical_scalar1552 hp hk cap mark
  refine ⟨m,re,Bscalar.reindex (Equiv.sumCongr (Equiv.refl _) re.symm),slot,?_,?_,?_⟩
  · intro j
    simp [hM]
  · rintro ⟨s,t⟩
    have hsp : sp (re ⟨s,t⟩) = s := (fiber s t).property
    refine ⟨hsp,?_⟩
    have hJ' := hJ (re ⟨s,t⟩)
    dsimp only at hJ'
    simp only [Basis.reindex_apply,Equiv.sumCongr_symm,Equiv.symm_symm]
    change Bscalar (.inr (re ⟨s,t⟩)) = _
    change sp (re ⟨s,t⟩) = s at hsp
    rw [hJ']
    simp only [sp] at hsp
    rw [hsp]
  · intro s t h
    rfl

#print axioms higher_actual_scalar_slot_index1624
end RectangularH3.LowDeficit
