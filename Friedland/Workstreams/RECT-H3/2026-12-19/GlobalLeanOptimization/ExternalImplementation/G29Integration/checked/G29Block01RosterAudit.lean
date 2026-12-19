import G29Block01DataAudit

namespace RectangularH3.External.G29
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- The nonzero directions of a literal pair are confined to one physical
block. For ordinary/shared star rows we check that the exact ordered
centre/leaf pair comes from the declared star and the owner is the same. -/
def validatePoint01 (p : Nat × Nat × List Nat) : Bool :=
  if hi : p.1 < 608 then
    if hj : p.2.1 < 608 then
      let i : Fin 608 := ⟨p.1,hi⟩
      let j : Fin 608 := ⟨p.2.1,hj⟩
      let ks := p.2.2
      if i = j then decide (ks=[0] ∨ ks=[1])
      else
        decide (owner i = owner j ∧ (ks=[0] ∨ ks=[1] ∨ ks=[0,1])) &&
          starRoster01.any (fun (g,w,d) =>
            let stop := endExclusive g
            let center := stop-(w+1)
            decide (ks=d ∧ min p.1 p.2.1 = center ∧
              center < max p.1 p.2.1 ∧ max p.1 p.2.1 < stop))
    else false
  else false

theorem reducedPointRecipe01_valid : reducedPointRecipe01.all validatePoint01 = true := by
  decide +kernel

theorem selectedPoint01_valid (i : Fin 2208) :
    validatePoint01 (selectedPoint01 i) = true := by
  apply List.all_eq_true.mp reducedPointRecipe01_valid
  unfold selectedPoint01
  exact List.getElem_mem _

#print axioms reducedPointRecipe01_valid
#print axioms selectedPoint01_valid
end RectangularH3.External.G29
