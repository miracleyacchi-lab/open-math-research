import MultiPhysical
import MultiTableFast
import U2Front109
namespace RectangularH3.U2Jan.MultiJoint
open RankTable MultiLedger CertificateScope Endpoint Boundary
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
variable {a b c : ℕ}

theorem grids (h : (a,b,c)∈passed) : GridSpan a b c (expected a b c) :=
  MultiPlane.sound (eligible h)

theorem finite_block : passed.toFinset.card=5690 ∧
    ∀ a b c, (a,b,c)∈passed → (a,b,c)∈whole ∧ Radial a b c (expected a b c) :=
  ⟨(List.toFinset_card_of_nodup MultiLedger.count.2).trans MultiLedger.count.1,
   fun _ _ _ h => ⟨RankTable.mem.mpr (MultiLedger.inside h),equivalence.mpr (grids h)⟩⟩

theorem short_iff :
    (∀ a b c, CertificateScope.short a b c → GridSpan a b c (expected a b c)) ↔
    (∀ a b c, Front109.Small a b c → MultiPlane.check a b c=false →
      Radial a b c (expected a b c)) := by
  rw [Front109.short_iff]
  refine ⟨fun h x y z e _ => h x y z e,?_⟩
  intro h a b c s
  cases he : MultiPlane.check a b c with
  | false => exact h a b c s he
  | true => exact equivalence.mpr (MultiPlane.sound he)

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Front109.Upper a b t →
       MultiPlane.check a b (a+b-2+t)=false → Goal a b t) := by
  rw [Front109.central_iff P]
  refine ⟨fun h a b t p o _ => h a b t p o,?_⟩
  intro h a b t p o
  cases he : MultiPlane.check a b (a+b-2+t) with
  | false => exact h a b t p o he
  | true => exact MultiPlane.sound he

theorem former_example : Front109.Upper 8 20000 13337 ∧ Goal 8 20000 13337 :=
  ⟨Front109.upper_example,MultiPlane.sound MultiPlane.central_hit⟩

#print axioms grids
#print axioms finite_block
#print axioms short_iff
#print axioms central_iff
#print axioms former_example
end RectangularH3.U2Jan.MultiJoint
