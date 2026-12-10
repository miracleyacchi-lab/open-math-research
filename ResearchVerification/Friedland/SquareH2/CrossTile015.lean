import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",2], ["U",1]), GF(101), seed 20276208, original retry 0. -/
private def d15 : Data 4 1 6 0 2 := {
  rx := #[53,3,93,80,4,56,19,64,60,22,88,84,70,80,28,86,96,70]
  ry := #[33,33,0,0,69,43,0,0,82,51,0,0,0,0,22,16,0,0,15,26,0,0,36,34]
  sx := #[]
  sz := #[]
  py := #[63,40,30,2,47,93,20,52]
  pz := #[63,17] }
private def inv15 : Array ℤ := #[
  75,91,94,13,42,39,9,85,54,60,32,53,
  45,95,16,28,54,0,35,97,59,5,9,78,
  53,34,94,28,99,56,58,93,48,31,29,59,
  19,31,42,20,34,53,100,5,39,85,7,47,
  0,25,24,49,32,49,60,41,93,2,31,50,
  16,5,84,55,4,22,49,12,78,33,36,80,
  19,35,100,76,95,2,51,91,84,45,55,73,
  95,20,40,98,67,36,80,56,22,21,22,72,
  8,91,30,3,4,32,99,72,24,52,33,28,
  49,20,22,100,22,65,40,33,23,88,64,40,
  18,83,90,59,64,64,89,15,65,84,60,69,
  64,77,15,57,66,84,70,39,94,0,69,44
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check15 : ∀ i j : Row 4 1,
    (((matrix d15 * inverse (b:=4) (c:=1) (r:=6) (s:=0) (e:=2) inv15 : Matrix (Row 4 1) (Row 4 1) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 12,
      (productFin d15 inv15 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 4 1 i) (rowCode 4 1 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 4 1).injective.eq_iff] using he


theorem tile15 : ∃ d : Data 4 1 6 0 2,
    respects 1 2 d ∧ FullBasis d := by
  refine ⟨d15,?_,checked d15 inv15 (by decide) check15⟩
  unfold respects
  decide +kernel
#print axioms tile15

end ResearchVerification.Friedland.SatelliteCrossCertificates
