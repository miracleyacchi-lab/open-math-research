import U2FiniteEdges
import U2Grid1583
import U2Word64

namespace RectangularH3.U2Jan.Replay
open CertificateScope RankTable Endpoint
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
variable {a b c : ℕ}

def sixtyOne : List Triple := Check1583.table
theorem count : sixtyOne.length=61 ∧ sixtyOne.Nodup := by decide +kernel
theorem admitted : sixtyOne.all admits=true := by decide +kernel
theorem limitOK : Check1583.table.all (fun p => decide (p.1*p.2.1*p.2.2≤1583))=true :=
  by decide +kernel

theorem valid (h : (a,b,c)∈sixtyOne) : finite a b c := by
  have he := List.all_eq_true.mp admitted _ h
  unfold admits at he
  dsimp only at he
  obtain ⟨lo,up,ab,bd,dd,eq,rv⟩ := of_decide_eq_true he
  obtain ⟨ht,hq,h1,h2,h3,h4,h5,h6⟩ := rv
  rw [←eq] at h1 h2 h3 h4 h6
  exact ⟨_,lo,up,ab,bd,dd,ht,hq,eq,h1,h2,h3,h4,h5,h6⟩

theorem proved (h : (a,b,c)∈sixtyOne) : GridSpan a b c (expected a b c) := by
  have ok := valid h
  exact Check1583.grid ok (of_decide_eq_true (List.all_eq_true.mp limitOK _ h))

def rest : Finset Triple := RankTable.whole \ sixtyOne.toFinset

theorem rest_count : rest.card=55957 := by
  have sub : sixtyOne.toFinset ⊆ RankTable.whole := by
    rintro ⟨a,b,c⟩ h
    exact RankTable.mem.mpr (valid (List.mem_toFinset.mp h))
  rw [rest,Finset.card_sdiff_of_subset sub,RankTable.exact_count,List.toFinset_card_of_nodup count.2,count.1]

theorem small (h : finite a b c) (v : a*b*c≤1583) : (a,b,c)∈sixtyOne :=
  Check1583.inside h v

theorem minVol (h : (a,b,c)∈rest) : 1584≤a*b*c := by
  obtain ⟨e,f⟩ := Finset.mem_sdiff.mp h
  exact Nat.lt_of_not_ge (fun v => f (List.mem_toFinset.mpr (small (RankTable.mem.mp e) v)))

theorem reduction :
    Endpoint.H2 ↔ (∀ a b c, (a,b,c)∈rest → Narrow.Left a b c → Radial a b c (expected a b c)) := by
  rw [as_table]
  constructor
  · exact fun h a b c u _ => equivalence.mpr (h a b c (RankTable.mem.mp (Finset.mem_sdiff.mp u).1))
  intro h a b c f
  by_cases ok : (a,b,c)∈sixtyOne
  · exact proved ok
  have inRest : (a,b,c)∈rest :=
    Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ok (List.mem_toFinset.mp e)⟩
  exact Narrow.reduce (fun bad => equivalence.mp (h _ _ _ inRest bad))

theorem all_sixtyOne :
    sixtyOne.toFinset.card=61 ∧ rest.card=55957 ∧
    ∀ a b c, (a,b,c)∈sixtyOne → (a,b,c)∈RankTable.whole ∧ Radial a b c (expected a b c) :=
  ⟨(List.toFinset_card_of_nodup count.2).trans count.1,rest_count,
    fun _ _ _ h => ⟨RankTable.mem.mpr (valid h),equivalence.mpr (proved h)⟩⟩

theorem first_unlisted : (6,11,24) ∈ rest ∧ Narrow.Left 6 11 24 ∧ 6*11*24=1584 := by
  have f : finite 6 11 24 := by
    refine ⟨10,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  refine ⟨Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ?_⟩,⟨by decide +kernel,?_⟩,rfl⟩
  · exact (by decide +kernel : (6,11,24) ∉ sixtyOne) (List.mem_toFinset.mp e)
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem resolved : GridSpan 5 13 24 (expected 5 13 24) := proved (by decide +kernel)

#print axioms first_unlisted
#print axioms resolved
#print axioms Sixteen.block
#print axioms Sixteen.xtime64_correct
#print axioms Sixteen.xor64_correct
#print axioms Submission.initial_grid
#print axioms Submission.central_iff
#print axioms Submission.short_iff
#print axioms Submission.middle_of_arrays
#print axioms Submission.examples
#print axioms Boundary.core_grid
#print axioms Room.root_band
#print axioms Compact.Plan.from_raw
#print axioms Interpolate.regularize
#print axioms all_sixtyOne
#print axioms reduction
#print axioms minVol
#print axioms Repeat.lemma810
#print axioms Uniform.all_inputs
#print axioms Window.by_windows
#print axioms Interpolate.simultaneous_free
end RectangularH3.U2Jan.Replay
