import BandWindow0InitialSliceData

namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 20000000 in
theorem win0_slice_free_literal (s : Fin 3) :
    (win0K s).submatrix (fun g => win0SliceSplit (.inr g)) id =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 1009)) := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;> decide +kernel

/-- The actual conormal determines the three initial slice coefficient
vectors by restricting first to the pair free indices and then to the
literal slice free indices. No replacement sample is used. -/
theorem win0_bind_initial_coefficients
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u=0)
    (hPair : ∀ v : Fin 13 × Fin 13 → ZMod 1009,
      (pairMatrix pilot1395.coordX pilot1395.coordY).mulVec v=0 →
        pairPilotN.mulVec (v ∘ pairPilotFree) = v)
    (hA : ∀ s, win0SlicePhysical s=win0SliceA s)
    (hN : ∀ s, win0SliceA s*win0K s=0)
    (hL : ∀ s, (win0SliceL s*win0SliceA s).submatrix id
      (fun p => win0SliceSplit (.inl p))=1) :
    ∃ d : Fin 3 → Fin 10 → ZMod 1009, ∀ s,
      (pairPilotN*win0K s).mulVec (d s) =
      fun p => u (p.1,p.2,Fin.castLE (by decide : 3 ≤ 95) s) := by
  let v (s : Fin 3) (p : Fin 13 × Fin 13) :=
    u (p.1,p.2,Fin.castLE (by decide : 3 ≤ 95) s)
  let t (s : Fin 3) := v s ∘ pairPilotFree
  refine ⟨fun s j => t s (win0SliceSplit (.inr j)),fun s => ?_⟩
  have hp : pairPilotN.mulVec (t s) = v s :=
    hPair _ (actual_pair_equations _ _ _ u hu (Fin.castLE (by decide : 3 ≤ 95) s))
  have ha := initial_literal_slice_equations pilot1395 (by decide) u hu
    (Fin.castLE (by decide : 3 ≤ 95) s)
  let X : Fin 13 → ZMod 1009 := pilot1395.coordX (win0SliceMark s)
  let Y : Fin 13 → ZMod 1009 := pilot1395.coordY (win0SliceMark s)
  have hz : (retainedArmRows X Y).mulVec (v s) = 0 := by
    funext r
    cases r with
    | inl i =>
      rw [retainedArmRows_left]
      exact ha.1 i.val
    | inr i =>
      rw [retainedArmRows_right]
      exact ha.2 i.val
  have hz' : (win0SliceA s).mulVec (t s) = 0 := by
    rw [← hA s]
    funext i
    change ((retainedArmRows X Y * pairPilotN).mulVec (t s)) (win0ArmIndex i) = _
    rw [← Matrix.mulVec_mulVec,hp,hz]
    rfl
  have hK : (win0K s).mulVec (fun j => t s (win0SliceSplit (.inr j))) = t s :=
    exact_of_free_and_pivot _ _ _ win0SliceSplit (hN s) (win0_slice_free_literal s) (hL s) _ hz'
  rw [← Matrix.mulVec_mulVec,hK,hp]

#print axioms win0_bind_initial_coefficients
end RectangularH3.LowDeficit.BAND
