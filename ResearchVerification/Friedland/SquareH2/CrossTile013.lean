import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",1], ["U",2]), GF(101), seed 20274208, original retry 0. -/
private def d13 : Data 2 2 3 0 2 := {
  rx := #[58,67,37,25,14,96,8,62,49]
  ry := #[68,91,20,94,92,31]
  sx := #[]
  sz := #[]
  py := #[89,57,43,3]
  pz := #[11,55,54,32] }
private def inv13 : Array ℤ := #[
  94,76,78,32,24,28,50,49,12,14,25,75,
  3,29,81,40,33,16,83,36,67,8,92,18,
  77,80,23,41,77,80,23,41,92,30,97,28,
  51,83,88,69,51,83,88,69,57,69,33,89,
  0,67,35,39,0,9,65,58,0,37,54,14,
  97,53,64,96,7,84,90,34,40,76,67,50,
  1,93,18,58,48,20,42,68,74,14,90,88,
  7,45,44,52,88,3,31,55,25,2,85,27,
  93,64,94,56,21,34,31,55,44,52,43,60,
  53,50,25,96,65,88,11,18,33,54,32,34,
  56,9,39,73,6,19,59,69,69,67,21,16,
  85,84,61,8,18,57,45,92,33,54,76,5
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check13 : ∀ i j : Row 2 2,
    (((matrix d13 * inverse (b:=2) (c:=2) (r:=3) (s:=0) (e:=2) inv13 : Matrix (Row 2 2) (Row 2 2) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 12,
      (productFin d13 inv13 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 2 2 i) (rowCode 2 2 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 2 2).injective.eq_iff] using he


theorem tile13 : ∃ d : Data 2 2 3 0 2,
    respects 1 2 d ∧ FullBasis d := by
  refine ⟨d13,?_,checked d13 inv13 (by decide) check13⟩
  unfold respects
  decide +kernel
#print axioms tile13

end ResearchVerification.Friedland.SatelliteCrossCertificates
