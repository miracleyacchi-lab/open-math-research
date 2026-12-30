import FBV4ActualOrbitFromRowLocalV7_2039
import FBV4RowDispatchFamilies2039

/- Exact three independent original all-q offer implications; only the
   actual local ordered pairs on that literal format are required. -/
namespace RectangularH3.FBOriginalV24
open RectangularH3.PaperPencil
theorem v4_original_offer25_125_of_row_local (h0:V4LocalWitness 0) (h1:V4LocalWitness 1) (h2:V4LocalWitness 2) (h3:V4LocalWitness 3) (h4:V4LocalWitness 4):
    ∃mark:Fin 6↪Fin 452,QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=125)
      (R:=Fin 19) (B:=Fin 19) mark :=
  v4_poly_orbit_from_row_local_witnesses 0 (v4_row125_local h0 h1 h2 h3 h4)

theorem v4_original_offer25_124_of_row_local (h0:V4LocalWitness 0) (h1:V4LocalWitness 1) (h5:V4LocalWitness 5) (h6:V4LocalWitness 6) (h7:V4LocalWitness 7):
    ∃mark:Fin 6↪Fin 451,QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=124)
      (R:=Fin 19) (B:=Fin 19) mark :=
  v4_poly_orbit_from_row_local_witnesses 1 (v4_row124_local h0 h1 h5 h6 h7)

theorem v4_original_offer27_154_of_row_local (h8:V4LocalWitness 8) (h9:V4LocalWitness 9) (h10:V4LocalWitness 10) (h11:V4LocalWitness 11) (h12:V4LocalWitness 12) (h13:V4LocalWitness 13) (h14:V4LocalWitness 14) (h15:V4LocalWitness 15) (h16:V4LocalWitness 16) (h17:V4LocalWitness 17) (h18:V4LocalWitness 18):
    ∃mark:Fin 6↪Fin 545,QROriginalOrbitSeed2039 (a:=27) (b:=27) (c:=154)
      (R:=Fin 21) (B:=Fin 21) mark :=
  v4_poly_orbit_from_row_local_witnesses 2 (v4_row154_local h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18)

#print axioms v4_original_offer25_125_of_row_local
#print axioms v4_original_offer25_124_of_row_local
#print axioms v4_original_offer27_154_of_row_local
end RectangularH3.FBOriginalV24
