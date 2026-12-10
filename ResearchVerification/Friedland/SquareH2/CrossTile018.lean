import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",3], ["U",1]), GF(101), seed 20279210, original retry 2. -/
private def d18 : Data 6 1 9 0 3 := {
  rx := #[14,50,87,16,81,46,8,75,97,49,87,67,31,36,38,73,75,97,77,16,63,68,30,26,53,57,69]
  ry := #[90,43,0,0,0,0,98,9,0,0,0,0,21,97,0,0,0,0,0,0,75,56,0,0,0,0,67,89,0,0,0,0,88,63,0,0,0,0,0,0,65,17,0,0,0,0,89,62,0,0,0,0,27,81]
  sx := #[]
  sz := #[]
  py := #[98,59,47,13,11,52,72,21,52,14,36,41,1,2,10,56,13,48]
  pz := #[61,34,54] }
private def inv18 : Array ℤ := #[
  59,71,36,88,44,61,13,82,75,17,12,6,30,83,76,59,91,36,
  71,82,90,99,50,43,20,18,96,55,87,91,79,20,9,59,28,56,
  57,38,3,2,86,32,72,43,71,85,14,1,23,2,5,92,95,0,
  58,58,78,3,51,7,11,56,30,19,74,10,7,98,81,66,29,75,
  53,92,36,81,75,100,68,67,37,65,9,55,80,64,23,90,75,36,
  90,57,43,60,6,33,11,90,96,21,90,5,14,5,1,51,94,49,
  56,76,6,3,65,68,92,71,45,40,29,68,89,58,9,52,70,51,
  4,75,67,42,97,78,0,79,55,13,25,58,32,15,30,82,69,78,
  81,70,54,73,30,15,18,58,32,59,69,44,21,41,65,31,83,94,
  84,46,20,67,22,89,31,47,86,42,71,88,89,13,74,70,55,75,
  21,83,45,52,85,84,78,19,100,56,62,84,44,13,92,40,17,27,
  46,69,42,50,68,79,34,80,53,68,91,64,66,61,58,98,95,27,
  77,22,6,47,95,84,50,69,18,96,20,18,89,1,96,100,43,56,
  0,6,67,83,31,51,68,3,19,36,11,40,97,70,51,32,97,5,
  25,48,29,64,55,66,38,15,15,22,62,54,87,25,29,87,86,62,
  52,4,14,47,17,87,39,67,70,71,36,26,4,88,32,30,57,17,
  23,81,55,78,42,78,38,58,11,38,2,35,85,24,90,42,21,29,
  97,0,37,4,69,9,71,35,96,26,25,62,36,15,80,45,6,9
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check18 : ∀ i j : Row 6 1,
    (((matrix d18 * inverse (b:=6) (c:=1) (r:=9) (s:=0) (e:=3) inv18 : Matrix (Row 6 1) (Row 6 1) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 18,
      (productFin d18 inv18 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 6 1 i) (rowCode 6 1 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 6 1).injective.eq_iff] using he


theorem tile18 : ∃ d : Data 6 1 9 0 3,
    respects 1 2 d ∧ FullBasis d := by
  refine ⟨d18,?_,checked d18 inv18 (by decide) check18⟩
  unfold respects
  decide +kernel
#print axioms tile18

end ResearchVerification.Friedland.SatelliteCrossCertificates
