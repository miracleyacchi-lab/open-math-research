import G29Mixed89FullLift
namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix FullPairRoles Mixed89
noncomputable section
set_option maxRecDepth 16000

theorem original_fixed34 (g : Fin 38) (hg : 4≤g.val) :
    ∃ (I : Type) (_ : Fintype I) (R : I → WideRow 608 25 47 75),
      (∀ j, WideBlockAllowed owner originalRoster exp01 (R j)) ∧
      (∀ j k, classify k ≠ g → (R j).2 k = 0) ∧
      ∃ x y, Function.Surjective (wideBlock classify g R x y).mulVec := by
  by_cases h4 : g=4
  · subst g
    exact ⟨Col89,inferInstance,fullRows89,original_mixed89_endpoint⟩
  · have hn : g.val ≠ 4 := fun h => h4 (Fin.ext h)
    exact original_full_width33 g (by omega)

theorem grid_fixed_g29_of_small4
    (small : ∀ g : Fin 38, g.val<4 →
      ∃ (I : Type) (_ : Fintype I) (R : I → WideRow 608 25 47 75),
        (∀ j, WideBlockAllowed owner originalRoster exp01 (R j)) ∧
        (∀ j k, classify k ≠ g → (R j).2 k = 0) ∧
        ∃ x y, Function.Surjective (wideBlock classify g R x y).mulVec) :
    RectangularH3.GridSpan 25 47 75 608 := by
  classical
  have h (g : Fin 38) :
      ∃ (I : Type) (_ : Fintype I) (R : I → WideRow 608 25 47 75),
        (∀ j, WideBlockAllowed owner originalRoster exp01 (R j)) ∧
        (∀ j k, classify k ≠ g → (R j).2 k = 0) ∧
        ∃ x y, Function.Surjective (wideBlock classify g R x y).mulVec := by
    by_cases hc : g.val<4
    · exact small g hc
    · exact original_fixed34 g (by omega)
  choose I FI R hA hS hRank using h
  let _ : ∀ g, Fintype (I g) := FI
  exact wide_grid_of_shared_block_recipes classify owner originalRoster exp01 exp01_pos
    R hA hS hRank

#print axioms original_fixed34
#print axioms grid_fixed_g29_of_small4
end
end RectangularH3.External.G29
