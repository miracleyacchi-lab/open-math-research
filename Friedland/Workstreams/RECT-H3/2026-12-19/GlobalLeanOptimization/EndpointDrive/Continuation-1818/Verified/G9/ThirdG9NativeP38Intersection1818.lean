import OfficialAfterP38AllWideG91818
import ThirdG9NativeP38PointData1818
import ThirdG9EarlierWidePoint1818

namespace RectangularH3.Backwards107

abbrev scopeP38BeforeMixedNative1818 :=
  afterHit (afterHit scopeAfterG29D2Both0203 thirdG9EvenWideHitP371300)
    thirdG9OddWideHit1444

/-- A genuine native endpoint left after even and odd wide, and removed
by the mixed cut of the actual official root. The point proof does not
supply or assume the root equivalence. -/
theorem mixed_g9_actual_p38_intersection1818 :
    Strict 14 117 155 ∧ scopeP38BeforeMixedNative1818 14 117 155 ∧
      Cap scopeP38BeforeMixedNative1818 14 117 155 ∧
      thirdG9MixedHit1702 14 117 155 ∧ expected 14 117 155=894 ∧
      ¬scopeAfterP38AllWideG91818 14 117 155 := by
  obtain ⟨hS,hP,hC⟩ := mixed_g9_point_p38_data_live1818
  obtain ⟨hE,hO,hM⟩ := mixed_g9_point_distinct_hits1818
  have hN : scopeAfterG29D2Both0203 14 117 155 := hP
  have hcN : Cap scopeAfterG29D2Both0203 14 117 155 := hC
  let E := afterHit scopeAfterG29D2Both0203 thirdG9EvenWideHitP371300
  have hCE : Cap E 14 117 155 := fun hu ht => hcN hu ht.1
  have hCEO : Cap scopeP38BeforeMixedNative1818 14 117 155 := fun hu ht => hCE hu ht.1
  have hpEO : scopeP38BeforeMixedNative1818 14 117 155 := ⟨⟨hN,hcN,hE⟩,hCE,hO⟩
  exact ⟨hS,hpEO,hCEO,hM,by decide +kernel,fun hk => hk.2.2 hM⟩

end RectangularH3.Backwards107
