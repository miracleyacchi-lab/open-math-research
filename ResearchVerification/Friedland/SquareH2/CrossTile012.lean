import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SatelliteCrossCertificates

/-! Original cross(["P",1], ["U",1]), GF(101), seed 20273208, original retry 0. -/
private def d12 : Data 2 1 3 0 1 := {
  rx := #[82,56,73,37,24,59,55,58,7]
  ry := #[2,19,47,7,18,14]
  sx := #[]
  sz := #[]
  py := #[61,45]
  pz := #[61] }
private def inv12 : Array ℤ := #[
  50,22,100,44,5,83,
  10,65,33,63,52,35,
  69,95,93,49,49,66,
  17,32,83,85,11,21,
  78,2,11,94,5,83,
  31,50,48,9,57,90
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check12 : ∀ i j : Row 2 1,
    (((matrix d12 * inverse (b:=2) (c:=1) (r:=3) (s:=0) (e:=1) inv12 : Matrix (Row 2 1) (Row 2 1) ℤ) i j : ℤ) : ZMod 101)=
      if i=j then 1 else 0 := by
  have H : ∀ i j : Fin 6,
      (productFin d12 inv12 i j : ZMod 101)=
        if i=j then 1 else 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro i j
  have he := H (rowCode 2 1 i) (rowCode 2 1 j)
  rw [productFin_eq] at he
  simpa only [(rowCode 2 1).injective.eq_iff] using he


theorem tile12 : ∃ d : Data 2 1 3 0 1,
    respects 1 2 d ∧ FullBasis d := by
  refine ⟨d12,?_,checked d12 inv12 (by decide) check12⟩
  unfold respects
  decide +kernel
#print axioms tile12

end ResearchVerification.Friedland.SatelliteCrossCertificates
