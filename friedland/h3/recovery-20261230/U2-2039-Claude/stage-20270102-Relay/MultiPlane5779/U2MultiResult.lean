import MultiCentral
import MultiFinite113
import MultiBand
import MultiFAB

namespace RectangularH3.U2Jan.MultiFinite113
open RankTable MultiLedger Endpoint CertificateScope
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 62000
variable {a b c:ℕ}

def Remaining (a b c:ℕ) :=
  (a,b,c) ∈ Advance113.rest ∧ Narrow.Left a b c ∧ MultiPlane.check a b c=false

theorem min_volume (h:Remaining a b c) : 2100≤a*b*c := by
  have low:=Advance113.minVol h.1
  have f:=RankTable.mem.mp (Finset.mem_sdiff.mp h.1).1
  apply Nat.le_of_not_lt
  intro v
  have e:=MultiBand.small f low (Nat.le_of_lt_succ v)
  have bad:=h.2.2
  simp only [Prod.mk.injEq] at e
  rw [e.1,e.2.1,e.2.2] at bad
  exact (by decide +kernel : MultiPlane.check 8 10 26 ≠ false) bad

theorem first : Remaining 5 14 30 ∧ 5*14*30=2100 := by
  have f : finite 5 14 30 := by
    refine ⟨8,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  have n : MultiPlane.check 5 14 30=false := by decide +kernel
  have np : (5,14,30)∉Advance113.certified := by decide +kernel
  refine ⟨⟨Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e=>np (List.mem_toFinset.mp e)⟩,
    ⟨by decide +kernel,?_⟩,n⟩,rfl⟩
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem endpoint : Endpoint.H2 ↔ ∀ a b c, Remaining a b c → Radial a b c (expected a b c) := by
  rw [Advance113.reduction]
  constructor
  · exact fun h a b c e=>h a b c e.1 e.2.1
  intro h a b c u v
  cases hit:MultiPlane.check a b c with
  | true => exact equivalence.mpr (MultiPlane.sound hit)
  | false => exact h a b c ⟨u,v,hit⟩

#print axioms min_volume
#print axioms first
#print axioms endpoint
#print axioms count
#print axioms proved
#print axioms exact_count
#print axioms MultiBand.below
#print axioms MultiCenter.central
#print axioms MultiCenter.central_iff
#print axioms Advance113.resolved
#print axioms MultiJoint.finite_block
#print axioms MultiJoint.short_iff
#print axioms MultiJoint.central_iff
#print axioms HalfFamily.old_upper
#print axioms HalfFamily.no_axis
#print axioms EvenDivisor.correct_multi_matrix
#print axioms EvenDivisor.virtual_multi
#print axioms EvenDivisor.global_multi
#print axioms EvenDivisor.underfill_multi
#print axioms MultiPlane.sound
#print axioms MultiPlane.first
#print axioms MultiPlane.second
#print axioms HalfBox.every_half
#print axioms HalfBox.both_reduced
#print axioms HalfBox.half_complete
#print axioms HalfBox.refine_boxes
#print axioms Repeat.lemma810
#print axioms High77.Assembly.restore
end RectangularH3.U2Jan.MultiFinite113
