import CenteredHallFixedGate

open scoped BigOperators
namespace RectangularH3.Centered

set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def pilotA : ℕ := 25
def pilotB : ℕ := 25
def pilotC : ℕ := 55
def pilotR : ℕ := (pilotA*pilotB*pilotC+(pilotA+pilotB-2+pilotC)-1)/(pilotA+pilotB-2+pilotC)
theorem pilotPos : 0<pilotA := by decide

theorem hallPilot_local : hallFixedLocal pilotPos pilotR pilotB pilotC 2 := by
  unfold hallFixedLocal
  decide +kernel

theorem hallPilot_balanced : rosterHallTotal pilotPos
      (hallShiftedDemand pilotPos pilotR pilotB pilotC) =
    rosterHallTotal pilotPos (hallLiteralSupply pilotPos pilotR pilotB) := by decide +kernel

theorem hallPilot_shift : hallRosterShiftCheck pilotPos
    (hallLiteralSupply pilotPos pilotR pilotB) (hallShiftedDemand pilotPos pilotR pilotB pilotC)
    2 (-30)=true := by decide +kernel

theorem hallPilot_originalSlots :
    let s := hallLiteralSupply pilotPos pilotR pilotB
    let d := hallShiftedDemand pilotPos pilotR pilotB pilotC
    let Q := rosterHallTotal pilotPos s
    let edge := finiteHallEdge pilotA pilotPos (rosterHallPrefix pilotPos s)
      (rosterHallPrefix pilotPos d) Q (-30)
    ∀ (j : Fin pilotA) (i : ℤ), Nonempty (Fin (s j) ≃
      (Σ t : Fin 3, Fin (edge j t.val).toNat)) ∧
      Nonempty (Fin (hallLiteralDemand pilotPos pilotR pilotB pilotC
          (hallOwner pilotPos (hallResidue pilotA pilotPos (i+2)) 2)) ≃
        (Σ t : Fin 3, Fin (edge (hallResidue pilotA pilotPos (i+t.val)) (2-t.val)).toNat)) :=
  hallFixedSlots pilotPos pilotR pilotB pilotC 2 (-30) hallPilot_balanced hallPilot_shift

#print axioms hallPilot_local
#print axioms hallPilot_originalSlots

end RectangularH3.Centered
