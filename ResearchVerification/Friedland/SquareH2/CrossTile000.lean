import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",1], ["P",1]), GF(101), seed 20261208, original retry 0. -/
private def d0 : Data 2 2 3 3 0 := {
  rx := #[65,21,86,86,46,40,57,29,76]
  ry := #[4,68,15,78,66,67]
  sx := #[76,82,83,73,56,75,47,8,7]
  sz := #[79,33,80,50,66,26]
  py := #[]
  pz := #[] }
private def inv0 : Array ℤ := #[
  91,72,67,88,84,15,78,30,22,74,70,92,
  44,77,53,68,16,67,47,24,75,59,60,51,
  71,13,6,55,82,43,45,54,62,34,50,55,
  12,34,52,82,16,24,89,69,85,100,17,42,
  59,8,74,66,61,58,51,6,88,39,79,89,
  51,60,68,53,7,100,68,18,26,19,70,63,
  19,56,90,99,21,19,44,80,43,54,56,55,
  13,15,36,9,0,21,38,9,26,35,68,4,
  7,21,3,14,39,85,63,66,38,90,100,92,
  1,90,0,78,92,24,8,94,45,80,35,87,
  31,2,94,73,49,47,82,8,79,99,47,12,
  92,5,79,58,88,40,63,19,96,89,50,82
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check0 : ∀ i j : Row 2 2,
    (((matrix d0 * inverse (b:=2) (c:=2) (r:=3) (s:=3) (e:=0) inv0 : Matrix (Row 2 2) (Row 2 2) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 12,
      (productFin d0 inv0 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 2 2 i) (rowCode 2 2 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 2 2).injective.eq_iff] using he


theorem tile0 : ∃ d : Data 2 2 3 3 0,
    respects 1 1 d ∧ FullBasis d := by
  refine ⟨d0,?_,checked d0 inv0 (by decide) check0⟩
  unfold respects
  decide +kernel
#print axioms tile0

end ResearchVerification.Friedland.SatelliteCrossCertificates
