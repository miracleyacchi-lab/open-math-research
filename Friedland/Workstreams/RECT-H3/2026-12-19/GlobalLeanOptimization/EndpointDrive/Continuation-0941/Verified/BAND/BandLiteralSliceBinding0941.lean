import BandWindow0InitialSliceData
import BandActualFront
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

/-- Every front slice is read on its original mark, not a new chart. -/
def pilotLiteralSlicePhysical0941 (s : Fin 95) :
    Matrix (Fin 24) (Fin 34) (ZMod 1009) :=
  let t : Fin 135 := Fin.castLE (by decide : 95 ≤ 135) s
  (retainedArmRows (K:=ZMod 1009) (a:=13) (b:=13)
    (pilot1395.coordX t) (pilot1395.coordY t) * pairPilotN).submatrix win0ArmIndex id

theorem pilotLiteralSlicePhysical_form_0941 (s : Fin 95) :
    pilotLiteralSlicePhysical0941 s =
      win0CSmallForm
        (pilot1395.coordX (Fin.castLE (by decide : 95 ≤ 135) s))
        (pilot1395.coordY (Fin.castLE (by decide : 95 ≤ 135) s))
        pairPilotN := win0_C_form _ _ _

/-- Pair-free coordinates, then the slice-free coordinates, both taken from
the same original conormal. -/
def pilotLiteralSliceCoeffs0941 (u : TensorIndex 13 13 95 → ZMod 1009)
    (s : Fin 95) (j : Fin 10) : ZMod 1009 :=
  let p := pairPilotFree (win0SliceSplit (.inr j))
  u (p.1,p.2,s)

theorem pilot_bind_literal_slice_0941
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u=0)
    (hPair : ∀ v : Fin 13 × Fin 13 → ZMod 1009,
      (pairMatrix pilot1395.coordX pilot1395.coordY).mulVec v=0 →
        pairPilotN.mulVec (v ∘ pairPilotFree)=v)
    (s : Fin 95) (K : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (hK : ∀ x : Fin 34 → ZMod 1009,
      (pilotLiteralSlicePhysical0941 s).mulVec x=0 →
        K.mulVec (fun j => x (win0SliceSplit (.inr j)))=x) :
    (pairPilotN * K).mulVec (pilotLiteralSliceCoeffs0941 u s) =
      fun p => u (p.1,p.2,s) := by
  let v : Fin 13 × Fin 13 → ZMod 1009 := fun p => u (p.1,p.2,s)
  let t := v ∘ pairPilotFree
  have hp : pairPilotN.mulVec t = v :=
    hPair _ (actual_pair_equations _ _ _ u hu s)
  have ha := initial_literal_slice_equations pilot1395 (by decide) u hu s
  let mark : Fin 135 := Fin.castLE (by decide : 95 ≤ 135) s
  let X : Fin 13 → ZMod 1009 := pilot1395.coordX mark
  let Y : Fin 13 → ZMod 1009 := pilot1395.coordY mark
  have hret : (retainedArmRows X Y).mulVec v = 0 := by
    funext r
    cases r with
    | inl i =>
      rw [retainedArmRows_left]
      exact ha.1 i.val
    | inr j =>
      rw [retainedArmRows_right]
      exact ha.2 j.val
  have hz : (pilotLiteralSlicePhysical0941 s).mulVec t=0 := by
    funext i
    change ((retainedArmRows X Y * pairPilotN).mulVec t) (win0ArmIndex i) = (0 : ZMod 1009)
    rw [← Matrix.mulVec_mulVec,hp,hret]
    rfl
  change (pairPilotN * K).mulVec (fun j => t (win0SliceSplit (.inr j))) = v
  rw [← Matrix.mulVec_mulVec,hK _ hz,hp]

#print axioms pilotLiteralSlicePhysical_form_0941
#print axioms pilot_bind_literal_slice_0941
end RectangularH3.LowDeficit.BAND
