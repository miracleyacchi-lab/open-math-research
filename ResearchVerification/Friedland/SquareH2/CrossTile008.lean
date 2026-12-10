import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["S",3], ["U",2]), GF(101), seed 20269208, original retry 0. -/
private def d8 : Data 3 2 3 0 4 := {
  rx := #[6,73,94,39,73,16,13,72,24]
  ry := #[1,0,0,0,1,0,0,0,1]
  sx := #[]
  sz := #[]
  py := #[22,17,50,1,73,48,1,45,1,48,56,54]
  pz := #[63,28,3,69,15,49,62,33] }
private def inv8 : Array ℤ := #[
  48,0,35,94,63,5,67,0,72,26,69,68,76,0,47,31,24,50,
  0,48,9,23,42,54,0,67,82,30,46,88,0,76,90,28,16,35,
  76,89,70,0,64,87,51,77,39,0,27,73,92,28,5,0,19,100,
  1,41,0,70,94,82,2,82,0,39,87,63,65,39,0,5,50,78,
  16,6,17,30,1,0,65,37,88,84,23,0,100,88,81,36,82,0,
  10,86,15,65,0,1,28,59,42,81,0,23,12,83,18,78,0,82,
  96,26,90,94,37,2,17,83,49,92,76,72,72,51,81,96,76,27,
  49,14,11,69,45,44,30,21,22,36,47,40,23,29,18,40,24,75,
  49,43,48,85,83,64,8,50,11,27,29,15,10,10,79,61,49,55,
  57,1,44,52,65,95,29,30,92,88,58,1,5,54,79,2,98,76,
  35,81,87,80,60,59,11,84,66,8,52,91,87,22,36,21,64,78,
  78,17,79,62,92,2,69,8,96,59,66,73,65,98,7,91,72,24,
  66,56,6,73,49,37,48,96,53,39,46,12,81,68,15,86,8,66,
  26,3,9,25,62,65,84,65,65,81,30,49,47,60,35,24,70,24,
  55,59,68,96,67,70,87,3,64,14,60,44,31,53,22,43,32,91,
  93,4,96,84,20,45,94,4,23,85,89,69,50,74,84,45,42,59,
  58,28,77,26,88,67,26,96,16,60,82,30,90,44,36,29,43,21,
  31,10,35,15,81,25,32,67,38,59,88,24,14,58,38,73,33,87
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check8 : ∀ i j : Row 3 2,
    (((matrix d8 * inverse (b:=3) (c:=2) (r:=3) (s:=0) (e:=4) inv8 : Matrix (Row 3 2) (Row 3 2) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 18,
      (productFin d8 inv8 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 3 2 i) (rowCode 3 2 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 3 2).injective.eq_iff] using he


theorem tile8 : ∃ d : Data 3 2 3 0 4,
    respects 0 2 d ∧ FullBasis d := by
  refine ⟨d8,?_,checked d8 inv8 (by decide) check8⟩
  unfold respects
  decide +kernel
#print axioms tile8

end ResearchVerification.Friedland.SatelliteCrossCertificates
