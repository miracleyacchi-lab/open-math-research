import HigherReserveActualSlotsLight1828

namespace RectangularH3.LowDeficit

/-- A physical spare-row slot, with the k coordinate cells first, followed
by the literal old-label allocation, not a fresh spare choice. -/
def higherT0ExtraSlot1331 {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) :
    (Fin p × Fin k) ↪ (Fin (a-(p+1)) × Fin (T-k)) :=
  finProdFinEquiv.toEmbedding.trans <| (finCongr (by simp)).toEmbedding.trans <|
    higherExtraRowSlot (p:=p+1) (k:=k) (t:=0) (T:=T)
      (Nat.succ_pos _) hp hk (Nat.zero_le _) (by simpa only [Nat.sub_zero] using cap)

def higherT0PhysicalSlot1331 {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) :
    ((Fin p × Fin k) ⊕ (Fin (a-(p+1)) × Fin k)) ↪
      (Fin (a-(p+1)) × Fin T) :=
  let ext := higherT0ExtraSlot1331 hp hk cap
  let e : Fin k ⊕ Fin (T-k) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  { toFun := Sum.elim (fun t => ((ext t).1, e (.inr (ext t).2)))
      (fun t => (t.1,e (.inl t.2)))
    inj' := by
      rintro (x|x) (y|y) h
      · have h₁ := congrArg Prod.fst h
        have h₂ := Sum.inr_injective (e.injective (congrArg Prod.snd h))
        exact congrArg Sum.inl (ext.injective (Prod.ext h₁ h₂))
      · cases e.injective (congrArg Prod.snd h)
      · cases e.injective (congrArg Prod.snd h)
      · have h₁ := congrArg Prod.fst h
        have h₂ := Sum.inl_injective (e.injective (congrArg Prod.snd h))
        exact congrArg Sum.inr (Prod.ext h₁ h₂) }

def higher_t0_slot_three_physical_coordinates1331 {B T : ℕ}
    (hT : T ≤ B/3) :
    (Fin T × Fin 3) ↪ Fin B :=
  (Function.Embedding.prodMap ⟨Fin.castLE hT, Fin.castLE_injective _⟩ (Function.Embedding.refl _)).trans
    (higherWidthSlots B 3)

#print axioms higherT0PhysicalSlot1331
#print axioms higher_t0_slot_three_physical_coordinates1331
end RectangularH3.LowDeficit
