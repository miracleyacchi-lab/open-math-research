import CenteredBlockSupport83

namespace RectangularH3.Centered.AmbientCharge
noncomputable section
variable {a : ℕ} {K E : Fin a → ℕ}

abbrev Receiver (g : Fin a) := Fin (K g) × Fin (E g)

def restrictReceiver (g : Fin a) : (Slots K E → ℂ) →ₗ[ℂ] (Receiver (K:=K) (E:=E) g → ℂ) where
  toFun v p := v ⟨g,p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blockSupported (g : Fin a) : Submodule ℂ (Slots K E → ℂ) where
  carrier := {v | ∀ i : Slots K E, i.1≠g → v i=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro v w hv hw i hi
    change v i + w i = 0
    rw [hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro t v hv i hi
    change t • v i = 0
    rw [hv i hi,smul_zero]

/-- Glue actual supported receiver preimages by summing them in
the same physical projected space. No independent center choice. -/
theorem top_of_supported_receiver_maps (S : Submodule ℂ (Slots K E → ℂ))
    (full : ∀ g : Fin a, (S ⊓ blockSupported g).map (restrictReceiver g)=⊤) :
    S=⊤ := by
  classical
  apply top_unique
  intro v _
  have hit (g : Fin a) : ∃ w : Slots K E → ℂ,
      w ∈ S ⊓ blockSupported g ∧ restrictReceiver g w = restrictReceiver g v := by
    apply Submodule.mem_map.mp
    rw [full g]
    exact Submodule.mem_top
  choose w hw hs using hit
  have mem : (∑ g : Fin a, w g) ∈ S := S.sum_mem fun g _ => (hw g).1
  have eq : (∑ g : Fin a, w g) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i.1]
    · exact congrFun (hs i.1) i.2
    · intro g _ hg
      exact (hw g).2 i (Ne.symm hg)
    · simp
  exact eq ▸ mem

#print axioms top_of_supported_receiver_maps
end
end RectangularH3.Centered.AmbientCharge
