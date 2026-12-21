import HigherActualT0SlotPlacement1331Light1828

namespace RectangularH3.LowDeficit

/-- The ordinary scalar labels on each literal spare row consume exactly
three original width coordinates. This directly supplies the injective
slot input to the nonvanishing prescription on the original allocation. -/
def higher_actual_slot_fibres1552
    {a p k T B : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (hT : T ≤ B/3)
    (s : Fin (a-(p+1))) :
    ({j : (Fin p × Fin k) ⊕ (Fin (a-(p+1)) × Fin k) //
      (higherT0PhysicalSlot1331 hp hk cap j).1 = s} × Fin 3) ↪ Fin B :=
  let aSlot := higherT0PhysicalSlot1331 hp hk cap
  let e : {j // (aSlot j).1 = s} ↪ Fin T :=
    ⟨fun j => (aSlot j.val).2, fun u v h => Subtype.ext
      (aSlot.injective (Prod.ext (u.property.trans v.property.symm) h))⟩
  (Function.Embedding.prodMap e (Function.Embedding.refl _)).trans
    (higher_t0_slot_three_physical_coordinates1331 hT)

#print axioms higher_actual_slot_fibres1552
end RectangularH3.LowDeficit
