import G29Block01DataAudit
namespace RectangularH3.External.G29
set_option maxRecDepth 12000
theorem shared01_first_recipe : selectedPoint01 (607 : Fin 2208) = (120,121,[0,1]) := by
  decide +kernel

theorem shared01_second_recipe : selectedPoint01 (608 : Fin 2208) = (121,120,[0,1]) := by
  decide +kernel

#print axioms shared01_first_recipe
#print axioms shared01_second_recipe
end RectangularH3.External.G29
