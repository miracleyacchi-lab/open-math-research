import MixedG9PointP371741

namespace RectangularH3.Backwards107

/-- The literal P38 data predicate, exactly the additional fixed tuple
cut in the native P38 source. No native official theorem is imported. -/
abbrev scopeP38PointData1818 : Scope :=
  afterHit scopeAfterG29D2425660203 (fun a b c => (a,b,c)=(4,27,72))

theorem mixed_g9_point_p38_data_live1818 :
    Strict 14 117 155 ∧ scopeP38PointData1818 14 117 155 ∧ Cap scopeP38PointData1818 14 117 155 := by
  obtain ⟨hs,hp,hcap⟩ := mixed_g9_point_p37_live1741
  have hd : (14,117,155)≠(4,27,72) := by decide +kernel
  exact ⟨hs,⟨hp,hcap,hd⟩,fun hu hnext => hcap hu hnext.1⟩

end RectangularH3.Backwards107
