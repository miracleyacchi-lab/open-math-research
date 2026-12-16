import SeedRouteBase
import QuotientSound
import QuotGF2Data7_11_14
import QuotGF2Data8_10_13
import B9Band8_10_20

/-! Only the genuinely new starts use a modular witness. The induction
takes place in the actual complex tangent map. -/
namespace RectangularH3.ShortPlateau

open QuotientBinary

theorem span_7_11_14 : SpanAt 7 11 14 :=
  complex_of_grid (quotient_grid (by decide) Q7_11_14_old Q7_11_14_proj)

theorem span_8_10_13 : SpanAt 8 10 13 :=
  complex_of_grid (quotient_grid (by decide) Q8_10_13_old Q8_10_13_proj)

theorem every_odd_seven_gap_three {b : ℕ} (hb : 7≤b) (hp : b%2=1) :
    GridSpan 7 b (b+3) (expected 7 b (b+3)) := by
  let k := (b-7)/2
  have hbe : b=7+2*k := by dsimp [k]; omega
  have hE := seven_gap_three_easy hb
  have hC : EasyWidth 7 (7+2*k) 3 (expected 7 (7+2*k) (7+2*k+3)) := by
    rwa [← hbe]
  obtain ⟨t,ht,hs,hj,hr⟩ := direct_seed (e:=7) (a:=7) (u:=3) (k:=k) (by decide) le_rfl
  let j := seedTick 7 3 7 t
  change j≤k at hj
  change ∀ m, j≤m → m≤k → _ at hr
  have hH : EasyWidth 7 (7+2*k) 3 (t+7*k) := by rw [← hr k hj le_rfl]; exact hC
  have ht₂ : t≤23 := by
    have he : expected 7 7 (7+3)=23 := by decide +kernel
    omega
  have htn : 22≤t := by norm_num [slope,D] at hs; omega
  have hseed : SpanAt 7 (7+2*j) (7+2*j+3) := by
    rcases (show t=22 ∨ t=23 by omega) with rfl|rfl
    · exact span_7_11_14
    · exact complex_of_grid (grid_through_eight 7 7 10 (by constructor <;> decide) (by decide))
  have hk := grid_on_easy_plateau (by decide) (by decide : 3+2<7) hj hr hH hseed
  rwa [← hbe] at hk

theorem every_eight_gap_three_easy {b : ℕ} (hb : 8≤b)
    (hE : EasyWidth 8 b 3 (expected 8 b (b+3))) :
    GridSpan 8 b (b+3) (expected 8 b (b+3)) := by
  apply from_ready_easy_seeds (by decide) hb (by decide) hE
  intro e t he ht _ hE'
  dsimp only
  intro _
  rcases he with rfl|rfl
  · have ht₂ : t≤29 := by
      have h : expected 8 8 (8+3)=29 := by decide +kernel
      omega
    have htl : 28≤t := by unfold EasyWidth at hE'; omega
    rcases (show t=28 ∨ t=29 by omega) with rfl|rfl
    · exact span_8_10_13
    · exact complex_of_grid (grid_through_eight 8 8 11 (by constructor <;> decide) (by decide))
  · have ht₂ : t≤32 := by
      have h : expected 8 (8+1) ((8+1)+3)=32 := by decide +kernel
      omega
    have htl : 32≤t := by unfold EasyWidth at hE'; omega
    have eq : t=32 := by omega
    subst t
    exact complex_of_grid (Binary.grid_band_8_9_10_20 (c:=12) (by constructor <;> decide) (by decide) (by decide))

#print axioms every_odd_seven_gap_three
#print axioms every_eight_gap_three_easy
end RectangularH3.ShortPlateau
