import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",1], ["U",3]), GF(101), seed 20275208, original retry 0. -/
private def d14 : Data 2 3 3 0 3 := {
  rx := #[99,39,34,88,18,10,11,14,53]
  ry := #[36,5,67,62,0,47]
  sx := #[]
  sz := #[]
  py := #[60,29,76,45,70,5]
  pz := #[61,9,96,25,88,12,94,44,45] }
private def inv14 : Array ℤ := #[
  28,4,30,40,52,87,59,95,56,41,23,21,11,16,19,59,6,45,
  29,61,98,74,65,62,7,60,55,91,54,8,15,42,89,94,58,46,
  22,37,78,84,77,84,68,96,85,76,36,76,88,47,9,33,5,33,
  99,12,19,79,75,43,99,12,19,79,75,43,20,82,12,18,58,75,
  97,85,19,76,42,43,97,85,19,76,42,43,40,59,12,48,85,75,
  53,89,100,3,26,60,53,89,100,3,26,60,76,19,10,71,43,6,
  11,85,14,1,0,0,20,26,53,11,0,0,49,94,44,32,0,0,
  97,88,63,0,1,0,57,59,87,0,11,0,74,89,97,0,32,0,
  29,50,41,0,0,1,16,45,47,0,0,11,19,85,100,0,0,32,
  10,86,5,4,95,2,96,58,48,80,82,40,19,22,60,100,52,50,
  51,75,76,93,12,97,15,28,58,25,13,63,52,23,26,77,36,89,
  89,18,95,91,15,96,94,61,47,11,34,56,77,36,89,43,87,72,
  5,47,85,26,2,38,63,67,61,35,26,90,19,17,20,33,88,56,
  1,70,17,23,95,88,17,79,87,100,31,84,38,34,40,66,75,11,
  67,44,28,26,2,38,34,57,73,75,99,63,79,76,30,11,63,86,
  76,5,7,79,65,91,100,81,73,14,78,89,16,17,44,79,65,91,
  52,30,42,80,85,18,90,83,96,85,84,57,88,43,40,81,4,46,
  70,87,41,30,95,32,56,9,53,24,76,66,4,80,11,77,25,35
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check14 : ∀ i j : Row 2 3,
    (((matrix d14 * inverse (b:=2) (c:=3) (r:=3) (s:=0) (e:=3) inv14 : Matrix (Row 2 3) (Row 2 3) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 18,
      (productFin d14 inv14 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 2 3 i) (rowCode 2 3 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 2 3).injective.eq_iff] using he


theorem tile14 : ∃ d : Data 2 3 3 0 3,
    respects 1 2 d ∧ FullBasis d := by
  refine ⟨d14,?_,checked d14 inv14 (by decide) check14⟩
  unfold respects
  decide +kernel
#print axioms tile14

end ResearchVerification.Friedland.SatelliteCrossCertificates
