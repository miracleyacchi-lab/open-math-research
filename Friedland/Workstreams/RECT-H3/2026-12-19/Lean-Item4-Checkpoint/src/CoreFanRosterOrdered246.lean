import CoreFanRosterGlue234
import CoreFanCommonOrdered243

/-! This form of the dispatch exposes the ordered matrices themselves,
as required by graph-differential surjectivity. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

theorem fan_roster_ordered246
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ i : Fin fanReceiptKeys232.length,
      fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      (∀ g : FanGroup231 A C,
        fanValid234 (fanFirst230 r) (fanHeight230 r+2) (fanWidth234 e g) (fanQuotient234 r e g)
          (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2 (fun i => w ⟨g,i⟩)) ∧
      ∀ g h, Function.Injective (actualCoreOrderedMatrix151 (k := fanHeight230 r+2)
        (fanRosterGeometry234 he w) g h).mulVec) := by
  unfold fanRosterGeometry234
  apply core_common_ordered243
  · intro g
    exact valid _ (fan_group_vertex_mem234 he g) _
  · intro g
    have hg := fan_group_vertex_mem234 he g
    have hr := fan_receipt_gate232 fanRankGate234 cert _ (fan_vertex_keys230 hg true)
    exact (show fanDiagGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ from hr) _
  · intro g h hne
    have hh := fan_pair_key231 he g h
    rw [decide_eq_false_iff_not.mpr hne] at hh
    have hr := fan_receipt_gate232 fanRankGate234 cert _ hh
    exact (show fanCrossGate234 (fanFirst230 r) (fanHeight230 r+2) _ _ _ _ from hr) _

#print axioms fan_roster_ordered246
end RectangularH3.FortyEight.SmallWide
