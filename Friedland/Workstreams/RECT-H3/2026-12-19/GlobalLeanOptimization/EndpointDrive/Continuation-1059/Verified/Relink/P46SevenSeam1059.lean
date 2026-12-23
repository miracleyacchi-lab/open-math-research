import P44SeamShape1059
import P46RankTopScope1059
namespace RectangularH3.Backwards107

/-- The only two remaining seam candidates at a=7 after the odd-width
bound are already consumed by older exact certificates. -/
theorem p46_seven_seam_no_scope1059 {b c : ℕ}
    (hs : Strict 7 b c) (hc : c=L 7 b) :
    ¬scopeAfterBalancedVariable1059 7 b c := by
  intro h
  have h44 := h.1.1
  obtain ⟨k,m,hk,ha,hb,hc',hm,hlt⟩ := p44_seam_remaining1059 hs (by decide) hc h44
  have h3 : k=3 := by omega
  subst k
  have hM : m=3 ∨ m=4 := by omega
  rcases hM with hM|hM
  · subst m
    have hB : b=7 := by omega
    have hC : c=12 := by omega
    rw [hB,hC] at h44
    have hhit : allPencilSpareHit0243 7 7 12 := by
      unfold allPencilSpareHit0243 ShortPencil.Wide.Certified ShortPencil.Wide.Gate
        ShortPencil.Wide.slots Packet.Multi.Spare.Slice
      decide +kernel
    exact p44_scope_no_hit1015 h44 _ (List.mem_of_getElem? (l:=p44ActualCutList1015) (i:=20) rfl) hhit
  · subst m
    have hB : b=9 := by omega
    have hC : c=14 := by omega
    rw [hB,hC] at h44
    exact p44_scope_no_hit1015 h44 _ (List.mem_of_getElem? (l:=p44ActualCutList1015) (i:=89) rfl)
      (show noncyclic7914Hit0258 7 9 14 from ⟨rfl,rfl,rfl⟩)

#print axioms p46_seven_seam_no_scope1059
end RectangularH3.Backwards107
