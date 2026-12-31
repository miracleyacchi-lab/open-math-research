import G13
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RectangularH3.ClaudeGale.G13
open RectangularH3.ClaudeGale Fast
theorem g0 : rangeOK (galeOK D) 0 1=true:=by decide +kernel
theorem g1 : rangeOK (galeOK D) 1 1=true:=by decide +kernel
theorem g2 : rangeOK (galeOK D) 2 1=true:=by decide +kernel
theorem g3 : rangeOK (galeOK D) 3 1=true:=by decide +kernel
theorem g4 : rangeOK (galeOK D) 4 1=true:=by decide +kernel
theorem g5 : rangeOK (galeOK D) 5 1=true:=by decide +kernel
theorem g6 : rangeOK (galeOK D) 6 1=true:=by decide +kernel
theorem g7 : rangeOK (galeOK D) 7 1=true:=by decide +kernel
theorem g8 : rangeOK (galeOK D) 8 1=true:=by decide +kernel
theorem g9 : rangeOK (galeOK D) 9 1=true:=by decide +kernel
theorem g10 : rangeOK (galeOK D) 10 1=true:=by decide +kernel
theorem g11 : rangeOK (galeOK D) 11 1=true:=by decide +kernel
theorem g12 : rangeOK (galeOK D) 12 1=true:=by decide +kernel
theorem g13 : rangeOK (galeOK D) 13 1=true:=by decide +kernel
theorem g14 : rangeOK (galeOK D) 14 1=true:=by decide +kernel
theorem g15 : rangeOK (galeOK D) 15 1=true:=by decide +kernel
theorem g16 : rangeOK (galeOK D) 16 1=true:=by decide +kernel
theorem g17 : rangeOK (galeOK D) 17 1=true:=by decide +kernel
theorem g18 : rangeOK (galeOK D) 18 1=true:=by decide +kernel
theorem g19 : rangeOK (galeOK D) 19 1=true:=by decide +kernel
theorem g20 : rangeOK (galeOK D) 20 1=true:=by decide +kernel
theorem g21 : rangeOK (galeOK D) 21 1=true:=by decide +kernel
theorem g22 : rangeOK (galeOK D) 22 1=true:=by decide +kernel
theorem g23 : rangeOK (galeOK D) 23 1=true:=by decide +kernel
theorem g24 : rangeOK (galeOK D) 24 1=true:=by decide +kernel
theorem g25 : rangeOK (galeOK D) 25 1=true:=by decide +kernel
theorem g26 : rangeOK (galeOK D) 26 1=true:=by decide +kernel
theorem g27 : rangeOK (galeOK D) 27 1=true:=by decide +kernel
theorem g28 : rangeOK (galeOK D) 28 1=true:=by decide +kernel
theorem g29 : rangeOK (galeOK D) 29 1=true:=by decide +kernel
theorem allG : ∀ t, galeOK D t=true:=by
  rintro ⟨i,hi⟩
  by_cases h0:i<1
  · exact of_rangeOK g0 i hi (by omega) (by omega)
  by_cases h1:i<2
  · exact of_rangeOK g1 i hi (by omega) (by omega)
  by_cases h2:i<3
  · exact of_rangeOK g2 i hi (by omega) (by omega)
  by_cases h3:i<4
  · exact of_rangeOK g3 i hi (by omega) (by omega)
  by_cases h4:i<5
  · exact of_rangeOK g4 i hi (by omega) (by omega)
  by_cases h5:i<6
  · exact of_rangeOK g5 i hi (by omega) (by omega)
  by_cases h6:i<7
  · exact of_rangeOK g6 i hi (by omega) (by omega)
  by_cases h7:i<8
  · exact of_rangeOK g7 i hi (by omega) (by omega)
  by_cases h8:i<9
  · exact of_rangeOK g8 i hi (by omega) (by omega)
  by_cases h9:i<10
  · exact of_rangeOK g9 i hi (by omega) (by omega)
  by_cases h10:i<11
  · exact of_rangeOK g10 i hi (by omega) (by omega)
  by_cases h11:i<12
  · exact of_rangeOK g11 i hi (by omega) (by omega)
  by_cases h12:i<13
  · exact of_rangeOK g12 i hi (by omega) (by omega)
  by_cases h13:i<14
  · exact of_rangeOK g13 i hi (by omega) (by omega)
  by_cases h14:i<15
  · exact of_rangeOK g14 i hi (by omega) (by omega)
  by_cases h15:i<16
  · exact of_rangeOK g15 i hi (by omega) (by omega)
  by_cases h16:i<17
  · exact of_rangeOK g16 i hi (by omega) (by omega)
  by_cases h17:i<18
  · exact of_rangeOK g17 i hi (by omega) (by omega)
  by_cases h18:i<19
  · exact of_rangeOK g18 i hi (by omega) (by omega)
  by_cases h19:i<20
  · exact of_rangeOK g19 i hi (by omega) (by omega)
  by_cases h20:i<21
  · exact of_rangeOK g20 i hi (by omega) (by omega)
  by_cases h21:i<22
  · exact of_rangeOK g21 i hi (by omega) (by omega)
  by_cases h22:i<23
  · exact of_rangeOK g22 i hi (by omega) (by omega)
  by_cases h23:i<24
  · exact of_rangeOK g23 i hi (by omega) (by omega)
  by_cases h24:i<25
  · exact of_rangeOK g24 i hi (by omega) (by omega)
  by_cases h25:i<26
  · exact of_rangeOK g25 i hi (by omega) (by omega)
  by_cases h26:i<27
  · exact of_rangeOK g26 i hi (by omega) (by omega)
  by_cases h27:i<28
  · exact of_rangeOK g27 i hi (by omega) (by omega)
  by_cases h28:i<29
  · exact of_rangeOK g28 i hi (by omega) (by omega)
  by_cases h29:i<30
  · exact of_rangeOK g29 i hi (by omega) (by omega)
  omega
#print axioms allG
end RectangularH3.ClaudeGale.G13
