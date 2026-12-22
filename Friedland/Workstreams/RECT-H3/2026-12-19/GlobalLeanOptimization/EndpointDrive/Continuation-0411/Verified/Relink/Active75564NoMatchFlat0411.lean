import HallRotation0411
import HallFlatMax2All0411
import HallFlatMax300411
import HallFlatMax310411
import HallFlatMax320411
import HallFlatMax330411
import HallFlatMax400411
import HallFlatMax410411
import HallFlatMax420411
import HallFlatMax430411
import HallFlatMax440411

namespace RectangularH3.Backwards107

theorem no_active_75564_0411 : ¬ activePermutationHit0338 7 55 64 := by
  intro h
  obtain ⟨d,ρ,hD,hs,hρ⟩ := active_75564_forces_match0411 h
  obtain ⟨d',ρ',hmax,hlo,hhi,hs',hρ'⟩ := width_match_max_front0411 hD hs ρ hρ
  have hD' (i : Fin 7) : d' i≤4 := (hmax i).trans hhi
  obtain ⟨d0,d1,d2,d3,d4,d5,hl,hu,hd⟩ := width_vector_complete0411 hD' hs'
  rw [hd] at hlo
  change 2≤d0.val at hlo
  have h1 := hmax 1
  rw [hd] at h1
  change d1.val≤d0.val at h1
  have h2 := hmax 2
  rw [hd] at h2
  change d2.val≤d0.val at h2
  have h3 := hmax 3
  rw [hd] at h3
  change d3.val≤d0.val at h3
  have h4 := hmax 4
  rw [hd] at h4
  change d4.val≤d0.val at h4
  have h5 := hmax 5
  rw [hd] at h5
  change d5.val≤d0.val at h5

  have hc : ∃ code, combinedCheck0411 (widthVector0411 d0 d1 d2 d3 d4 d5) code=true := by
    fin_cases d0
    · change 2≤0 at hlo; omega
    · change 2≤1 at hlo; omega
    · exact hall_max_2all_0411 d1 d2 d3 d4 d5 h1 h2 h3 h4 h5 hl hu
    · fin_cases d1
      · exact hall_max_30_0411 d2 d3 d4 d5 h2 h3 h4 h5 hl hu
      · exact hall_max_31_0411 d2 d3 d4 d5 h2 h3 h4 h5 hl hu
      · exact hall_max_32_0411 d2 d3 d4 d5 h2 h3 h4 h5 hl hu
      · exact hall_max_33_0411 d2 d3 d4 d5 h2 h3 h4 h5 hl hu
      · change 4≤3 at h1; omega
    · fin_cases d1
      · exact hall_max_40_0411 d2 d3 d4 d5 hl hu
      · exact hall_max_41_0411 d2 d3 d4 d5 hl hu
      · exact hall_max_42_0411 d2 d3 d4 d5 hl hu
      · exact hall_max_43_0411 d2 d3 d4 d5 hl hu
      · exact hall_max_44_0411 d2 d3 d4 d5 hl hu

  obtain ⟨code,hc⟩ := hc
  exact combined_no_match0411 hD' hs' (by rw [hd]; exact hc) ρ' hρ'

#print axioms no_active_75564_0411
end RectangularH3.Backwards107
