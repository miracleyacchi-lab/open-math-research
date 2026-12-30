import FBV4AllLocalWitnessesV4_2039
import FBV4ActualOrbitFromLocalV4_2039

/- Source-only final original physical offer endpoint. The targets are
   exactly the three fixed V.4 row dimensions and ranks, suitable for
   the exact conditional original scalar strong49/50/704 bridge. -/
namespace RectangularH3.FBOriginalV24
open RectangularH3.PaperPencil

theorem v4_original_offer25_125 :
    ∃mark:Fin 6↪Fin 452,QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=125)
      (R:=Fin 19) (B:=Fin 19) mark :=
  v4_poly_orbit_from_local_witnesses 0 v4_all_local_witnesses

theorem v4_original_offer25_124 :
    ∃mark:Fin 6↪Fin 451,QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=124)
      (R:=Fin 19) (B:=Fin 19) mark :=
  v4_poly_orbit_from_local_witnesses 1 v4_all_local_witnesses

theorem v4_original_offer27_154 :
    ∃mark:Fin 6↪Fin 545,QROriginalOrbitSeed2039 (a:=27) (b:=27) (c:=154)
      (R:=Fin 21) (B:=Fin 21) mark :=
  v4_poly_orbit_from_local_witnesses 2 v4_all_local_witnesses

#print axioms v4_original_offer25_125
#print axioms v4_original_offer25_124
#print axioms v4_original_offer27_154
end RectangularH3.FBOriginalV24
