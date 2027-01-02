import U2Submission
namespace RectangularH3.U2Jan.Submission
open CertificateScope Expanded
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000
variable {a b c : ℕ}

def bound (a : ℕ) := if a=5 then 12 else if a=6 then 10 else if a=7 then 9 else 8

def entry (a b d : ℕ) : Bool :=
  if 5≤a ∧ a≤b ∧ b<bound a ∧ Row.valid a b d then
    decide ((a,b,Row.endpoint a b d) ∈ sixty)
  else true

theorem enumerated : Row.all (fun a => Row.all (fun b =>
    Row.all (entry a b) (3*b-(a+b-2)+1)) 12) 12=true := by decide +kernel

theorem initial (h : finite a b c) (hb : b<bound a) : (a,b,c) ∈ sixty := by
  obtain ⟨d,ha,_,hab,_,hd,he,hq,hc,h1,h2,h3,h4,h5,h6⟩ := h
  have bl : b<12 := by unfold bound at hb;split_ifs at hb <;> omega
  have v := Row.allAt (n:=12) (i:=a) enumerated (by omega)
  have w := Row.allAt (n:=12) (i:=b) v bl
  have ht := Row.allAt (i:=d) (f:=entry a b) (n:=3*b-(a+b-2)+1) w (Nat.lt_succ_of_le hd)
  change c=Row.endpoint a b d at hc
  subst c
  have ok : Row.valid a b d := ⟨he,hq,h1,h2,h3,h4,h5,h6⟩
  unfold entry at ht
  rw [if_pos ⟨ha,hab,hb,ok⟩] at ht
  exact of_decide_eq_true ht

theorem initial_grid (h : finite a b c) (hb : b<bound a) :
    GridSpan a b c (expected a b c) := proved (initial h hb)

theorem finite_limits (h : (a,b,c)∈rest) :
    bound a≤b ∧ 8≤b ∧ 1560≤a*b*c := by
  obtain ⟨e,f⟩ := Finset.mem_sdiff.mp h
  have z : bound a≤b := Nat.le_of_not_gt fun w =>
    f (List.mem_toFinset.mpr (initial (RankTable.mem.mp e) w))
  refine ⟨z,?_,minVol h⟩
  unfold bound at z
  split_ifs at z <;> omega

theorem first_gap : (5,13,24) ∈ rest ∧ Narrow.Left 5 13 24 ∧ 5*13*24=1560 := by
  have f : finite 5 13 24 := by
    refine ⟨10,?_⟩
    unfold edgeSeven middle
    dsimp only
    decide +kernel
  refine ⟨Finset.mem_sdiff.mpr ⟨RankTable.mem.mpr f,fun e => ?_⟩,⟨by decide +kernel,?_⟩,rfl⟩
  · exact (by decide +kernel : (5,13,24) ∉ sixty) (List.mem_toFinset.mp e)
  rintro ⟨_,_,t,_,z⟩
  rcases z with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

#print axioms initial_grid
#print axioms finite_limits
#print axioms first_gap
end RectangularH3.U2Jan.Submission
