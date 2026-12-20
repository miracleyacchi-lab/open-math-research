import G29Block01OrdinaryOrder
namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Point lookup uses the certified physical order, not a new witness. -/
def fastPointPair01 (k i : Nat) : Nat × Nat :=
  let p := reducedPointRecipe01[(if k = 0 then
      if i < 607 then i + 1 else if i < 1101 then i + 611 else i + 1107
    else if i = 0 then 608 else if i < 607 then i + 609 else i + 1105)]!
  (p.1,p.2.1)

theorem fastPointPair01_eq (k : Fin 2) (i : Fin 1103) :
    fastPointPair01 k.val i.val =
      ((selectedPoint01 (ordinaryPick01 k i)).1,
        (selectedPoint01 (ordinaryPick01 k i)).2.1) := by
  let j := ordinaryPick01 k i
  have h : ordinaryPhysicalIndex01 k i < reducedPointRecipe01.length := by
    rw [← ordinaryPick01_physical]
    simpa only [reducedPointRecipe01_size] using (selectedCol01 j).isLt
  unfold fastPointPair01
  change (let p := reducedPointRecipe01[(ordinaryPhysicalIndex01 k i)]!; (p.1,p.2.1)) = _
  rw [getElem!_pos reducedPointRecipe01 (ordinaryPhysicalIndex01 k i) h]
  have he : reducedPointRecipe01[(ordinaryPhysicalIndex01 k i)]'h = selectedPoint01 j := by
    unfold selectedPoint01
    congr 1
    exact (ordinaryPick01_physical k i).symm
  rw [he]
#print axioms fastPointPair01_eq
end RectangularH3.External.G29
