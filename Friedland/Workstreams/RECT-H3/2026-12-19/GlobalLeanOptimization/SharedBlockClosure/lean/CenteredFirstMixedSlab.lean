import CenteredWidthCover
import CenteredPairedFirstSlab
import CenteredProductionA25B037
import CenteredProductionA25B039
import CenteredProductionA25B041
import CenteredProductionA25B043
import CenteredGroupA25B045N04
import CenteredGroupA25B049N04
import CenteredGroupA25B053N04
import CenteredGroupA25B057N04

namespace RectangularH3.Centered.ResidueGridAudit

def checkedMixedSlab25 : List (MassBlock 25) :=
  [⟨25,12,fun _ hb ht _ hd s hs hg => paired_first_slab_mass hb ht hd s hs hg⟩,
   MassBlock.ofOld range_25_37_ok, MassBlock.ofOld range_25_39_ok,
   MassBlock.ofOld range_25_41_ok, MassBlock.ofOld range_25_43_ok,
   MassBlock.ofNew group_25_45_4_ok, MassBlock.ofNew group_25_49_4_ok,
   MassBlock.ofNew group_25_53_4_ok, MassBlock.ofNew group_25_57_4_ok]

/-- Checking only the interval list, not re-evaluating any groups. -/
theorem firstMixedSlab25_check :
    (List.range 36).all (fun i => checkedMixedSlab25.any (massBlockCovers (25+i)))=true := by decide +kernel

theorem firstMixedSlab25_mass (b : Nat) (hl : 25≤b) (hh : b<61) : WidthMass 25 b := by
  have hm : b-25∈List.range 36 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp firstMixedSlab25_check _ hm
  have he : 25+(b-25)=b := by omega
  rw [he] at h
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp h
  have ok : q.lo≤b ∧ b<q.lo+q.n := of_decide_eq_true hq
  exact q.sound b ok.1 ok.2

#print axioms firstMixedSlab25_mass
end RectangularH3.Centered.ResidueGridAudit
