import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",1], ["S",3]), GF(101), seed 20262208, original retry 0. -/
private def d1 : Data 2 3 3 3 1 := {
  rx := #[19,0,62,87,85,40,39,29,97]
  ry := #[50,14,3,64,24,94]
  sx := #[72,90,9,66,32,86,81,76,19]
  sz := #[1,0,0,0,1,0,0,0,1]
  py := #[61,7]
  pz := #[45,41,58] }
private def inv1 : Array ℤ := #[
  46,67,91,99,56,57,39,46,29,58,16,89,50,63,17,42,92,7,
  73,85,97,7,15,43,26,59,52,53,25,76,65,42,27,20,52,23,
  26,79,27,44,60,31,48,6,96,59,46,15,19,17,75,68,12,63,
  22,12,57,80,4,69,15,61,67,76,30,28,78,55,95,14,21,51,
  47,57,50,64,27,18,79,7,57,95,10,60,46,57,16,53,93,66,
  18,78,77,46,26,35,41,43,26,2,94,40,52,4,94,16,86,31,
  84,25,43,0,42,68,15,85,47,27,12,92,87,22,38,33,69,81,
  27,96,76,69,27,92,11,72,22,3,8,71,78,71,93,24,82,68,
  44,56,23,90,86,36,89,49,20,61,39,6,71,21,8,84,98,83,
  64,40,37,49,47,82,9,35,24,99,100,4,49,15,28,32,70,65,
  75,76,57,84,59,69,27,16,67,13,89,28,39,79,95,51,32,51,
  58,25,54,36,87,76,76,45,5,85,87,85,89,78,90,74,23,43,
  90,14,77,28,28,56,3,16,9,10,14,52,58,89,61,80,52,37,
  34,49,87,42,50,47,55,5,13,15,72,82,87,31,29,19,10,67,
  36,68,25,92,90,67,82,9,85,4,69,23,3,76,85,32,18,53,
  64,37,5,85,46,22,56,45,36,52,42,6,39,77,42,12,90,47,
  93,10,55,2,37,40,94,34,93,44,25,66,33,29,58,49,68,12,
  68,87,10,84,29,44,9,13,72,30,66,12,73,20,84,38,26,94
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check1 : ∀ i j : Row 2 3,
    (((matrix d1 * inverse (b:=2) (c:=3) (r:=3) (s:=3) (e:=1) inv1 : Matrix (Row 2 3) (Row 2 3) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 18,
      (productFin d1 inv1 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 2 3 i) (rowCode 2 3 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 2 3).injective.eq_iff] using he


theorem tile1 : ∃ d : Data 2 3 3 3 1,
    respects 1 0 d ∧ FullBasis d := by
  refine ⟨d1,?_,checked d1 inv1 (by decide) check1⟩
  unfold respects
  decide +kernel
#print axioms tile1

end ResearchVerification.Friedland.SatelliteCrossCertificates
