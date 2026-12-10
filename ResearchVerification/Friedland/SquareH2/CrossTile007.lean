import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["S",3], ["U",1]), GF(101), seed 20268208, original retry 0. -/
private def d7 : Data 3 1 3 0 2 := {
  rx := #[88,100,14,63,31,78,61,78,54]
  ry := #[1,0,0,0,1,0,0,0,1]
  sx := #[]
  sz := #[]
  py := #[93,81,80,30,30,69]
  pz := #[24,35] }
private def inv7 : Array ℤ := #[
  41,18,49,37,100,59,48,26,82,
  93,63,20,44,7,92,39,59,54,
  1,30,48,61,12,100,63,72,95,
  99,70,89,39,59,54,37,100,59,
  34,10,16,21,53,82,98,11,58,
  26,73,36,1,30,48,17,34,92,
  29,54,77,25,43,89,72,39,22,
  91,3,25,26,65,34,7,8,33,
  65,31,90,7,8,33,32,43,19
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check7 : ∀ i j : Row 3 1,
    (((matrix d7 * inverse (b:=3) (c:=1) (r:=3) (s:=0) (e:=2) inv7 : Matrix (Row 3 1) (Row 3 1) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 9,
      (productFin d7 inv7 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 3 1 i) (rowCode 3 1 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 3 1).injective.eq_iff] using he


theorem tile7 : ∃ d : Data 3 1 3 0 2,
    respects 0 2 d ∧ FullBasis d := by
  refine ⟨d7,?_,checked d7 inv7 (by decide) check7⟩
  unfold respects
  decide +kernel
#print axioms tile7

end ResearchVerification.Friedland.SatelliteCrossCertificates
