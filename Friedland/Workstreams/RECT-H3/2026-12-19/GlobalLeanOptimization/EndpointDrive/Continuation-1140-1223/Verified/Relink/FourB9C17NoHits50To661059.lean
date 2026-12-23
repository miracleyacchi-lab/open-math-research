import Five510P45Scope1059
namespace RectangularH3.Backwards107
open ShortPencil.Wide EarlyTransport46
set_option maxRecDepth 4000
theorem four_b9_c17_nohit50_1059 : ¬oddPencilActualHit2320 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold oddPencilActualHit2320 OddGate2320
  simp only [hr]
  rintro (⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
    ⟨_,hc,t,u,ht,ho,ha,hm,hB,hu,hrank⟩ |
    ⟨_,hc,t,u,ht,he,ha,hm,hB,hu,hrank⟩)
  · norm_num [L] at ha hm hB hu hrank
    have ht3 : t=3 := by omega
    subst t
    have hu0 : u=0 := by omega
    subst u
    omega
  · norm_num [L] at ha hB
    have ht3 : t=3 := by omega
    subst t
    omega
  · norm_num at hc
theorem four_b9_c17_nohit51_1059 : ¬mixedPencilActualHit2342 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold mixedPencilActualHit2342 MixedThreeGate2342
  simp only [hr]
  rintro (⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
    ⟨_,_,hc,t,u,ht,ho,ha,hm,hB,hU,hrank⟩ |
    ⟨_,_,hc,t,u,ht,he,ha,hm,hB,hU,hrank⟩)
  · norm_num [L] at ha hm hB hU hrank
    have ht3 : t=3 := by omega
    subst t
    omega
  · norm_num [L] at ha hB
    have ht3 : t=3 := by omega
    subst t
    omega
  · norm_num at hc
theorem four_b9_c17_nohit52_1059 : ¬d2Literal458Hit2342 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold d2Literal458Hit2342; decide +kernel
theorem four_b9_c17_nohit53_1059 : ¬d2FirstPressureHit0005 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold d2FirstPressureHit0005; decide +kernel
theorem four_b9_c17_nohit54_1059 : ¬d2SixElevenHit0005 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold d2SixElevenHit0005; decide +kernel
theorem four_b9_c17_nohit55_1059 : ¬fixedBandHit0027 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold fixedBandHit0027; decide +kernel
theorem four_b9_c17_nohit56_1059 : ¬fixedG29Hit0203 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold fixedG29Hit0203; decide +kernel
theorem four_b9_c17_nohit57_1059 : ¬fixedD242566Hit0203 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold fixedD242566Hit0203; decide +kernel
theorem four_b9_c17_nohit58_1059 : ¬fixedD242772Hit0203 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold fixedD242772Hit0203; decide +kernel
theorem four_b9_c17_nohit59_1059 : ¬thirdG9EvenWideHitP371300 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_⟩; omega
theorem four_b9_c17_nohit60_1059 : ¬thirdG9OddWideHit1444 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_⟩; omega
theorem four_b9_c17_nohit61_1059 : ¬thirdG9MixedHit1702 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,_,_⟩; omega
theorem four_b9_c17_nohit62_1059 : ¬centered157Hit1818 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold centered157Hit1818; decide +kernel
theorem four_b9_c17_nohit63_1059 : ¬centeredPureQuotaPairHit1858 4 9 17 := by
  have hr : expected 4 9 17=22 := by decide
  unfold centeredPureQuotaPairHit1858; decide +kernel
theorem four_b9_c17_nohit64_1059 : ¬evenPureQuotaHit1858 4 9 17 := by
  rintro ⟨n,m0,m1,q0,q1,hA,hN⟩
  have hmin := hN.minPairs
  omega
theorem four_b9_c17_nohit65_1059 : ¬pureNumericRosterHit1858 4 9 17 := by
  intro h
  exact Nonempty.elim h (fun w => (by decide : ¬8≤4) w.ha)
#print axioms four_b9_c17_nohit50_1059
#print axioms four_b9_c17_nohit51_1059
#print axioms four_b9_c17_nohit52_1059
#print axioms four_b9_c17_nohit53_1059
#print axioms four_b9_c17_nohit54_1059
#print axioms four_b9_c17_nohit55_1059
#print axioms four_b9_c17_nohit56_1059
#print axioms four_b9_c17_nohit57_1059
#print axioms four_b9_c17_nohit58_1059
#print axioms four_b9_c17_nohit59_1059
#print axioms four_b9_c17_nohit60_1059
#print axioms four_b9_c17_nohit61_1059
#print axioms four_b9_c17_nohit62_1059
#print axioms four_b9_c17_nohit63_1059
#print axioms four_b9_c17_nohit64_1059
#print axioms four_b9_c17_nohit65_1059
end RectangularH3.Backwards107
