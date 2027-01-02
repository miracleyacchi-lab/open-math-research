import U2Replay
import U2TrimBridge
import U2T6_11_24
import U2T6_12_22
import U2T7_10_23
import U2T7_11_21
import U2T5_12_27
import U2V5_13_25
import U2T7_9_26
import U2T6_12_23
import U2T8_8_26
import U2V5_14_24
import U2T6_10_28
import U2T7_11_22
import U2T6_11_26
import U2T6_13_22
import U2V5_14_25
import U2T7_10_25
import U2V5_13_27
import U2T7_9_28
import U2T7_11_23
import U2T8_8_28
import U2T6_13_23
import U2V5_12_30
import U2V5_15_24
import U2T6_10_30
import U2T6_12_25
import U2T8_9_25
import U2T6_11_28
import U2T7_12_22
import U2T6_12_26
import U2T6_13_24
import U2T8_9_26
import U2V5_15_25
import U2V5_13_29
import U2V5_14_27
import U2T7_9_30
import U2T7_10_27
import U2V5_16_24
import U2T8_8_30
import U2T7_11_25
import U2T7_12_23
import U2T6_13_25
import U2T7_10_28
import U2T6_11_30
import U2T7_11_26
import U2T6_12_28
import U2T6_14_24
import U2T7_9_32
import U2T8_9_28
namespace RectangularH3.U2Jan.Advance109
open CertificateScope RankTable Endpoint
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
variable {a b c : ℕ}

def fresh : List Triple := [(6,11,24),(6,12,22),(7,10,23),(7,11,21),(5,12,27),(5,13,25),(7,9,26),(6,12,23),(8,8,26),(5,14,24),(6,10,28),(7,11,22),(6,11,26),(6,13,22),(5,14,25),(7,10,25),(5,13,27),(7,9,28),(7,11,23),(8,8,28),(6,13,23),(5,12,30),(5,15,24),(6,10,30),(6,12,25),(8,9,25),(6,11,28),(7,12,22),(6,12,26),(6,13,24),(8,9,26),(5,15,25),(5,13,29),(5,14,27),(7,9,30),(7,10,27),(5,16,24),(8,8,30),(7,11,25),(7,12,23),(6,13,25),(7,10,28),(6,11,30),(7,11,26),(6,12,28),(6,14,24),(7,9,32),(8,9,28)]
def certified : List Triple := fresh ++ Replay.sixtyOne
theorem count : certified.length= 109 ∧ certified.Nodup := by decide +kernel
theorem admitted : certified.all admits=true := by decide +kernel
theorem valid (h : (a,b,c)∈certified) : finite a b c := by
  have he := List.all_eq_true.mp admitted _ h
  unfold admits at he
  dsimp only at he
  obtain ⟨lo,up,ab,bd,dd,eq,rv⟩ := of_decide_eq_true he
  obtain ⟨ht,hq,h1,h2,h3,h4,h5,h6⟩ := rv
  rw [←eq] at h1 h2 h3 h4 h6
  exact ⟨_,lo,up,ab,bd,dd,ht,hq,eq,h1,h2,h3,h4,h5,h6⟩

theorem proved (h : (a,b,c)∈certified) : GridSpan a b c (expected a b c) := by
  rcases List.mem_append.mp h with h|h
  · simp only [fresh,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Binary.trimmed_grid (a:=6) (b:=11) (c:=24) (r:=41) (by decide) Trim.pass6_11_24
    · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=22) (r:=42) (by decide) Trim.pass6_12_22
    · exact Binary.trimmed_grid (a:=7) (b:=10) (c:=23) (r:=43) (by decide) Trim.pass7_10_23
    · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=21) (r:=44) (by decide) Trim.pass7_11_21
    · exact Binary.trimmed_grid (a:=5) (b:=12) (c:=27) (r:=39) (by decide) Trim.pass5_12_27
    · exact Double.trimmed_grid (a:=5) (b:=13) (c:=25) (r:=40) (by decide) Trim.pass5_13_25
    · exact Binary.trimmed_grid (a:=7) (b:=9) (c:=26) (r:=41) (by decide) Trim.pass7_9_26
    · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=23) (r:=43) (by decide) Trim.pass6_12_23
    · exact Binary.trimmed_grid (a:=8) (b:=8) (c:=26) (r:=42) (by decide) Trim.pass8_8_26
    · exact Double.trimmed_grid (a:=5) (b:=14) (c:=24) (r:=41) (by decide) Trim.pass5_14_24
    · exact Binary.trimmed_grid (a:=6) (b:=10) (c:=28) (r:=40) (by decide) Trim.pass6_10_28
    · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=22) (r:=45) (by decide) Trim.pass7_11_22
    · exact Binary.trimmed_grid (a:=6) (b:=11) (c:=26) (r:=42) (by decide) Trim.pass6_11_26
    · exact Binary.trimmed_grid (a:=6) (b:=13) (c:=22) (r:=44) (by decide) Trim.pass6_13_22
    · exact Double.trimmed_grid (a:=5) (b:=14) (c:=25) (r:=42) (by decide) Trim.pass5_14_25
    · exact Binary.trimmed_grid (a:=7) (b:=10) (c:=25) (r:=44) (by decide) Trim.pass7_10_25
    · exact Double.trimmed_grid (a:=5) (b:=13) (c:=27) (r:=41) (by decide) Trim.pass5_13_27
    · exact Binary.trimmed_grid (a:=7) (b:=9) (c:=28) (r:=42) (by decide) Trim.pass7_9_28
    · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=23) (r:=46) (by decide) Trim.pass7_11_23
    · exact Binary.trimmed_grid (a:=8) (b:=8) (c:=28) (r:=43) (by decide) Trim.pass8_8_28
    · exact Binary.trimmed_grid (a:=6) (b:=13) (c:=23) (r:=45) (by decide) Trim.pass6_13_23
    · exact Double.trimmed_grid (a:=5) (b:=12) (c:=30) (r:=40) (by decide) Trim.pass5_12_30
    · exact Double.trimmed_grid (a:=5) (b:=15) (c:=24) (r:=43) (by decide) Trim.pass5_15_24
    · exact Binary.trimmed_grid (a:=6) (b:=10) (c:=30) (r:=41) (by decide) Trim.pass6_10_30
    · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=25) (r:=44) (by decide) Trim.pass6_12_25
    · exact Binary.trimmed_grid (a:=8) (b:=9) (c:=25) (r:=45) (by decide) Trim.pass8_9_25
    · exact Binary.trimmed_grid (a:=6) (b:=11) (c:=28) (r:=43) (by decide) Trim.pass6_11_28
    · exact Binary.trimmed_grid (a:=7) (b:=12) (c:=22) (r:=48) (by decide) Trim.pass7_12_22
    · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=26) (r:=45) (by decide) Trim.pass6_12_26
    · exact Binary.trimmed_grid (a:=6) (b:=13) (c:=24) (r:=46) (by decide) Trim.pass6_13_24
    · exact Binary.trimmed_grid (a:=8) (b:=9) (c:=26) (r:=46) (by decide) Trim.pass8_9_26
    · exact Double.trimmed_grid (a:=5) (b:=15) (c:=25) (r:=44) (by decide) Trim.pass5_15_25
    · exact Double.trimmed_grid (a:=5) (b:=13) (c:=29) (r:=42) (by decide) Trim.pass5_13_29
    · exact Double.trimmed_grid (a:=5) (b:=14) (c:=27) (r:=43) (by decide) Trim.pass5_14_27
    · exact Binary.trimmed_grid (a:=7) (b:=9) (c:=30) (r:=43) (by decide) Trim.pass7_9_30
    · exact Binary.trimmed_grid (a:=7) (b:=10) (c:=27) (r:=45) (by decide) Trim.pass7_10_27
    · exact Double.trimmed_grid (a:=5) (b:=16) (c:=24) (r:=45) (by decide) Trim.pass5_16_24
    · exact Binary.trimmed_grid (a:=8) (b:=8) (c:=30) (r:=44) (by decide) Trim.pass8_8_30
    · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=25) (r:=47) (by decide) Trim.pass7_11_25
    · exact Binary.trimmed_grid (a:=7) (b:=12) (c:=23) (r:=49) (by decide) Trim.pass7_12_23
    · exact Binary.trimmed_grid (a:=6) (b:=13) (c:=25) (r:=47) (by decide) Trim.pass6_13_25
    · exact Binary.trimmed_grid (a:=7) (b:=10) (c:=28) (r:=46) (by decide) Trim.pass7_10_28
    · exact Binary.trimmed_grid (a:=6) (b:=11) (c:=30) (r:=44) (by decide) Trim.pass6_11_30
    · exact Binary.trimmed_grid (a:=7) (b:=11) (c:=26) (r:=48) (by decide) Trim.pass7_11_26
    · exact Binary.trimmed_grid (a:=6) (b:=12) (c:=28) (r:=46) (by decide) Trim.pass6_12_28
    · exact Binary.trimmed_grid (a:=6) (b:=14) (c:=24) (r:=48) (by decide) Trim.pass6_14_24
    · exact Binary.trimmed_grid (a:=7) (b:=9) (c:=32) (r:=44) (by decide) Trim.pass7_9_32
    · exact Binary.trimmed_grid (a:=8) (b:=9) (c:=28) (r:=47) (by decide) Trim.pass8_9_28
  exact Replay.proved h

def rest : Finset Triple := RankTable.whole \ certified.toFinset

theorem rest_count : rest.card=55909 := by
  have sub : certified.toFinset ⊆ RankTable.whole := by
    rintro ⟨a,b,c⟩ h
    exact RankTable.mem.mpr (valid (List.mem_toFinset.mp h))
  rw [rest,Finset.card_sdiff_of_subset sub,RankTable.exact_count,List.toFinset_card_of_nodup count.2,count.1]

open Row in
def hit (a b d : Nat) :=
  let c := endpoint a b d
  if 5≤a ∧ a≤b ∧ Row.valid a b d ∧ a*b*c≤1959 then decide ((a,b,c)∈certified) else true

theorem scanned : Row.all (fun a => Row.all (fun b =>
    Row.all (hit a b) (3*b-(a+b-2)+1)) 17) 17 = true := by decide +kernel

open Row in
theorem small {a b c : Nat} (f : finite a b c) (v : a*b*c≤1959) : (a,b,c)∈certified := by
  obtain ⟨d,ha,_,hab,_,hd,he,hq,hc,h1,h2,h3,h4,h5,h6⟩ := f
  have hb : b<17 := by
    apply Nat.lt_of_not_ge
    intro ge
    have k := Nat.mul_le_mul (Nat.mul_le_mul ha ge) (show 25≤c by omega)
    omega
  have ha' := Row.allAt (n:=17) (i:=a) scanned (by omega)
  have hb' := Row.allAt (n:=17) (i:=b) ha' hb
  have ht := Row.allAt (i:=d) (f:=hit a b) (n:=3*b-(a+b-2)+1) hb' (Nat.lt_succ_of_le hd)
  change c=endpoint a b d at hc
  subst c
  have ok : Row.valid a b d := ⟨he,hq,h1,h2,h3,h4,h5,h6⟩
  unfold hit at ht
  dsimp only at ht
  rw [if_pos ⟨ha,hab,ok,v⟩] at ht
  exact of_decide_eq_true ht

theorem minVol (h : (a,b,c)∈rest) : 1960≤a*b*c := by
  obtain ⟨e,f⟩ := Finset.mem_sdiff.mp h
  exact Nat.lt_of_not_ge (fun v => f (List.mem_toFinset.mpr (small (RankTable.mem.mp e) v)))

theorem reduction :
    Endpoint.H2 ↔ (∀ a b c, (a,b,c)∈rest → Narrow.Left a b c → Radial a b c (expected a b c)) := by
  rw [as_table]
  constructor
  · exact fun h a b c u _ => equivalence.mpr (h a b c (RankTable.mem.mp (Finset.mem_sdiff.mp u).1))
  intro h a b c f
  by_cases ok : (a,b,c)∈certified
  · exact proved ok
  have inRest : (a,b,c)∈rest :=
    Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ok (List.mem_toFinset.mp e)⟩
  exact Narrow.reduce (fun bad => equivalence.mp (h _ _ _ inRest bad))

theorem all_certified :
    certified.toFinset.card= 109 ∧ rest.card=55909 ∧
    ∀ a b c, (a,b,c)∈certified → (a,b,c)∈RankTable.whole ∧ Radial a b c (expected a b c) :=
  ⟨(List.toFinset_card_of_nodup count.2).trans count.1,rest_count,
    fun _ _ _ h => ⟨RankTable.mem.mpr (valid h),equivalence.mpr (proved h)⟩⟩

theorem first_unlisted : (5,14,28) ∈ rest ∧ Narrow.Left 5 14 28 ∧ 5*14*28=1960 := by
  have f : finite 5 14 28 := by
    refine ⟨9,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  refine ⟨Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ?_⟩,⟨by decide +kernel,?_⟩,rfl⟩
  · exact (by decide +kernel : (5,14,28) ∉ certified) (List.mem_toFinset.mp e)
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem resolved : GridSpan 6 11 24 (expected 6 11 24) := proved (by decide +kernel)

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
#print axioms all_certified
#print axioms reduction
#print axioms minVol
#print axioms Repeat.lemma810
#print axioms Uniform.all_inputs
#print axioms Window.by_windows
#print axioms Interpolate.simultaneous_free
end RectangularH3.U2Jan.Advance109
