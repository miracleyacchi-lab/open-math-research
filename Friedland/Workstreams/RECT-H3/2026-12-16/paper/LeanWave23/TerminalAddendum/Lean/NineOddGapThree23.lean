import NineOddBandRouting23
import SeedThin9_25_28Final

namespace RectangularH3.SubmissionWave23
open SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave21

theorem nine25gap3_grid : GridSpan 9 25 28 (expected 9 25 28) :=
  QuotientBinary.seed_9_25_28

def nine_final_list23b := dropKey nine_final_list23 25 3

theorem nine_final_iff23b :
    SeedList 9 nine_final_list23 ↔ SeedList 9 nine_final_list23b :=
  seed_list_drop_iff nine25gap3_grid

theorem nine_final_count23b : nine_final_list23b.length=7 := by decide +kernel

theorem nine_odd_gap3_iff :
    NineOddBand 3 ↔ GridSpan 9 85 88 (expected 9 85 88) :=
  nine_odd_gap3_two_seeds.trans (and_iff_right nine25gap3_grid)

theorem nine_odd_gap3_below85 {b : ℕ} (hb : 9≤b) (hodd : b%2=1) (h85 : b<85) :
    GridSpan 9 b (b+3) (expected 9 b (b+3)) := by
  have hs := ShortPlateau.short_strict_of_gap (a:=9) (b:=b) (u:=3)
    (by decide) hb (by decide) (by decide)
  apply short9_noBase hs (by unfold L; omega)
  intro v hv hp hm
  rw [show b+3-b=3 by omega] at hm ⊢
  by_cases hc : (v,3)∈NineFinal.checked9
  · exact NineFinal.checked9_grid _ _ hc
  have hout : (v,3)∈NineFinal.outstanding9 := List.mem_filter.mpr ⟨hm,decide_eq_true hc⟩
  have hAll : NineFinal.outstanding9.all
    (fun j => decide (j.1%2=1 → j.2=3 → j.1<85 → j.1=25))=true := by decide +kernel
  have he := of_decide_eq_true (List.all_eq_true.mp hAll _ hout) (hp.trans hodd) rfl (by omega : v<85)
  change v=25 at he
  subst v
  exact nine25gap3_grid

#print axioms nine_final_count23b
#print axioms nine_odd_gap3_iff
#print axioms nine_odd_gap3_below85
end RectangularH3.SubmissionWave23
