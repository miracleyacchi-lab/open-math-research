import CenteredCap204Compressed
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_204
open Lean Elab Term in
elab "read204% " id:ident : term => do
  let stem := Name.num `_private.CenteredCap204BenchBase 0
  let n := stem ++ `RectangularH3.Centered.FloorRoster.NewBand26_103_204 ++ id.getId
  return mkConst n

noncomputable section
open Packet Histogram
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
private theorem massAll : ∀ g : Fin 26,
    slots g*cap g-(1651-size 1651 g-size 1651 (pred g)) ≤
      runMoment (dataRuns false g)+runMoment (dataRuns true g) := by decide +kernel

private theorem planDiff (i : Fin 26) : actualPlan.diff i = literalDiff i := rfl

theorem exactGrid_26_103_204_band : GridSpan 26 103 204 (expected 26 103 204) := by
  have hr : expected 26 103 204 = 1651 := by decide +kernel
  rw [hr]
  refine actualPlan.grid_of_literal_plan_bands (read204% ha) (read204% hn) (read204% hc) (read204% hp) (read204% hs)
    (fun g => (read204% donorBands) false g ((read204% validU) g)) (fun g => (read204% donorBands) true g ((read204% validV) g)) ?_ ?_
  · intro g
    change actualRunCap (size 1651 (source false g)) (size 1651 (source true g))
      (slots g) (cap g) ((read204% donorBands) false g ((read204% validU) g)).receipt.data
      ((read204% donorBands) true g ((read204% validV) g)).receipt.data = true
    simpa only [Plan.DonorBands.receipt_data, (read204% donorBands), dataRuns, planDiff, capAt] using compressed_cap204 g
  · intro g
    change slots g*cap g-(1651-size 1651 g-size 1651 (pred g)) ≤
      runMoment ((read204% donorBands) false g ((read204% validU) g)).receipt.data +
      runMoment ((read204% donorBands) true g ((read204% validV) g)).receipt.data
    simpa only [Plan.DonorBands.receipt_data, (read204% donorBands), dataRuns, planDiff] using massAll g

#print axioms exactGrid_26_103_204_band
end
end RectangularH3.Centered.FloorRoster.NewBand26_103_204
