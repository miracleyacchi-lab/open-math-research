import G13
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RectangularH3.ClaudeGale.G13
open RectangularH3.ClaudeGale Fast
theorem l0 : rangeOK (localOK D) 0 1=true:=by decide +kernel
theorem l1 : rangeOK (localOK D) 1 1=true:=by decide +kernel
theorem l2 : rangeOK (localOK D) 2 1=true:=by decide +kernel
theorem l3 : rangeOK (localOK D) 3 1=true:=by decide +kernel
theorem l4 : rangeOK (localOK D) 4 1=true:=by decide +kernel
theorem l5 : rangeOK (localOK D) 5 1=true:=by decide +kernel
theorem l6 : rangeOK (localOK D) 6 1=true:=by decide +kernel
theorem l7 : rangeOK (localOK D) 7 1=true:=by decide +kernel
theorem l8 : rangeOK (localOK D) 8 1=true:=by decide +kernel
theorem l9 : rangeOK (localOK D) 9 1=true:=by decide +kernel
theorem l10 : rangeOK (localOK D) 10 1=true:=by decide +kernel
theorem l11 : rangeOK (localOK D) 11 1=true:=by decide +kernel
theorem l12 : rangeOK (localOK D) 12 1=true:=by decide +kernel
theorem l13 : rangeOK (localOK D) 13 1=true:=by decide +kernel
theorem l14 : rangeOK (localOK D) 14 1=true:=by decide +kernel
theorem l15 : rangeOK (localOK D) 15 1=true:=by decide +kernel
theorem l16 : rangeOK (localOK D) 16 1=true:=by decide +kernel
theorem l17 : rangeOK (localOK D) 17 1=true:=by decide +kernel
theorem l18 : rangeOK (localOK D) 18 1=true:=by decide +kernel
theorem l19 : rangeOK (localOK D) 19 1=true:=by decide +kernel
theorem l20 : rangeOK (localOK D) 20 1=true:=by decide +kernel
theorem l21 : rangeOK (localOK D) 21 1=true:=by decide +kernel
theorem l22 : rangeOK (localOK D) 22 1=true:=by decide +kernel
theorem l23 : rangeOK (localOK D) 23 1=true:=by decide +kernel
theorem l24 : rangeOK (localOK D) 24 1=true:=by decide +kernel
theorem l25 : rangeOK (localOK D) 25 1=true:=by decide +kernel
theorem l26 : rangeOK (localOK D) 26 1=true:=by decide +kernel
theorem l27 : rangeOK (localOK D) 27 1=true:=by decide +kernel
theorem l28 : rangeOK (localOK D) 28 1=true:=by decide +kernel
theorem l29 : rangeOK (localOK D) 29 1=true:=by decide +kernel
theorem allL : ∀ t, localOK D t=true:=by
  rintro ⟨i,hi⟩
  by_cases h0:i<1
  · exact of_rangeOK l0 i hi (by omega) (by omega)
  by_cases h1:i<2
  · exact of_rangeOK l1 i hi (by omega) (by omega)
  by_cases h2:i<3
  · exact of_rangeOK l2 i hi (by omega) (by omega)
  by_cases h3:i<4
  · exact of_rangeOK l3 i hi (by omega) (by omega)
  by_cases h4:i<5
  · exact of_rangeOK l4 i hi (by omega) (by omega)
  by_cases h5:i<6
  · exact of_rangeOK l5 i hi (by omega) (by omega)
  by_cases h6:i<7
  · exact of_rangeOK l6 i hi (by omega) (by omega)
  by_cases h7:i<8
  · exact of_rangeOK l7 i hi (by omega) (by omega)
  by_cases h8:i<9
  · exact of_rangeOK l8 i hi (by omega) (by omega)
  by_cases h9:i<10
  · exact of_rangeOK l9 i hi (by omega) (by omega)
  by_cases h10:i<11
  · exact of_rangeOK l10 i hi (by omega) (by omega)
  by_cases h11:i<12
  · exact of_rangeOK l11 i hi (by omega) (by omega)
  by_cases h12:i<13
  · exact of_rangeOK l12 i hi (by omega) (by omega)
  by_cases h13:i<14
  · exact of_rangeOK l13 i hi (by omega) (by omega)
  by_cases h14:i<15
  · exact of_rangeOK l14 i hi (by omega) (by omega)
  by_cases h15:i<16
  · exact of_rangeOK l15 i hi (by omega) (by omega)
  by_cases h16:i<17
  · exact of_rangeOK l16 i hi (by omega) (by omega)
  by_cases h17:i<18
  · exact of_rangeOK l17 i hi (by omega) (by omega)
  by_cases h18:i<19
  · exact of_rangeOK l18 i hi (by omega) (by omega)
  by_cases h19:i<20
  · exact of_rangeOK l19 i hi (by omega) (by omega)
  by_cases h20:i<21
  · exact of_rangeOK l20 i hi (by omega) (by omega)
  by_cases h21:i<22
  · exact of_rangeOK l21 i hi (by omega) (by omega)
  by_cases h22:i<23
  · exact of_rangeOK l22 i hi (by omega) (by omega)
  by_cases h23:i<24
  · exact of_rangeOK l23 i hi (by omega) (by omega)
  by_cases h24:i<25
  · exact of_rangeOK l24 i hi (by omega) (by omega)
  by_cases h25:i<26
  · exact of_rangeOK l25 i hi (by omega) (by omega)
  by_cases h26:i<27
  · exact of_rangeOK l26 i hi (by omega) (by omega)
  by_cases h27:i<28
  · exact of_rangeOK l27 i hi (by omega) (by omega)
  by_cases h28:i<29
  · exact of_rangeOK l28 i hi (by omega) (by omega)
  by_cases h29:i<30
  · exact of_rangeOK l29 i hi (by omega) (by omega)
  omega
#print axioms allL
end RectangularH3.ClaudeGale.G13
