from pathlib import Path
p=Path(__file__).resolve().parent.parent
imports=['BandCoordinateGrid1522','BandPhysicalArm951522','GaleDonorElimination1522']+[f'BandPhysicalMark{i}1552' for i in range(1,17)]
s='\n'.join('import '+m for m in imports)+'''
namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate.Mixed1522
open RectangularH3.BandPilotGale Matrix
theorem arms_complete1552 (t : Big) (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (mark1532 t) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = (H t).mulVec w := by
  cases t with
  | inl i =>
    fin_cases i
'''
s+='    · exact actual_mark95_arm_containment1522 z hz\n'
for i in range(1,5):s+=f'    · exact actual_mark{i}_arm_containment1552 z hz\n'
s+='  | inr i =>\n    fin_cases i\n'
for i in range(5,17):s+=f'    · exact actual_mark{i}_arm_containment1552 z hz\n'
s+='''
theorem grid_13_13_95_of_coordinate_mixed1552
    (hRed : Function.Injective (galeReduced1422 lInt H).mulVec) : GridSpan 13 13 95 135 :=
  grid_13_13_95_of_coordinate_arms1522 H arms_complete1552 hRed
theorem grid_13_13_95_of_coordinate_1201552
    (h : Function.Injective (donorReduced1522 lInt H pi eta).mulVec) : GridSpan 13 13 95 135 :=
  grid_13_13_95_of_coordinate_mixed1552 (galeReduced_inj_of_donorReduced1522 lInt H pi eta hL hPi h)
#print axioms grid_13_13_95_of_coordinate_1201552
#print axioms arms_complete1552
#print axioms grid_13_13_95_of_coordinate_mixed1552
end RectangularH3.BandCoordinate1522
'''
(p/'BandPhysicalArmsComplete1552.lean').write_text(s)
