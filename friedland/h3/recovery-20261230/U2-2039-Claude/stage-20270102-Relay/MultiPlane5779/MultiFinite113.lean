import MultiJoint
import U2Advance113
namespace RectangularH3.U2Jan.MultiFinite113
open RankTable MultiLedger Endpoint CertificateScope
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
variable {a b c : ℕ}

def kept := Advance113.certified.filter (fun t => !hit t)
def paid := passed.toFinset ∪ kept.toFinset
def left := whole \ paid

theorem extra : kept.toFinset.card=89 := by
  have h : kept.Nodup := Advance113.count.2.filter _
  rw [List.toFinset_card_of_nodup h]
  decide +kernel

theorem separate : Disjoint passed.toFinset kept.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx h
  have e := List.all_eq_true.mp all_tests.2 _ (List.mem_toFinset.mp hx)
  have y := (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  simp [e] at y

theorem count : paid.card=5779 := by
  rw [paid,Finset.card_union_of_disjoint separate,MultiJoint.finite_block.1,extra]

theorem proved (h : (a,b,c)∈paid) :
    (a,b,c)∈whole ∧ GridSpan a b c (expected a b c) := by
  rcases Finset.mem_union.mp h with e|e
  · have hm:=List.mem_toFinset.mp e
    exact ⟨RankTable.mem.mpr (MultiLedger.inside hm),MultiJoint.grids hm⟩
  have hm := (List.mem_filter.mp (List.mem_toFinset.mp e)).1
  exact ⟨RankTable.mem.mpr (Advance113.valid hm),Advance113.proved hm⟩

theorem exact_count : left.card=50239 := by
  have sub : paid ⊆ whole := by rintro ⟨a,b,c⟩ h;exact (proved h).1
  rw [left,Finset.card_sdiff_of_subset sub,RankTable.exact_count,count]

theorem finite_iff :
    Endpoint.H2 ↔ ∀ a b c, (a,b,c)∈left → Narrow.Left a b c →
      MultiPlane.check a b c=false → Radial a b c (expected a b c) := by
  rw [as_table]
  constructor
  · exact fun h a b c u _ _ => equivalence.mpr (h a b c (RankTable.mem.mp (Finset.mem_sdiff.mp u).1))
  intro h a b c f
  by_cases e : (a,b,c)∈paid
  · exact (proved e).2
  have u : (a,b,c)∈left := Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,e⟩
  cases t : MultiPlane.check a b c with
  | true => exact MultiPlane.sound t
  | false => exact Narrow.reduce (fun bad => equivalence.mp (h _ _ _ u bad t))

#print axioms count
#print axioms proved
#print axioms exact_count
#print axioms finite_iff
end RectangularH3.U2Jan.MultiFinite113
