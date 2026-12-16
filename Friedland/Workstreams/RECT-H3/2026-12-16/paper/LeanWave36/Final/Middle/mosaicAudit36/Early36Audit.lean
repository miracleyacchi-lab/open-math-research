import Early35Run
import Early34TicketRoster

/-! The sample is not the full residual. Distinguish the sound
proof at *every* interval from the numerical count of terminal keys
not already hit by the previous directed scanner. -/
namespace RectangularH3.Middle36.Audit
open Middle34.Sample Middle35 Middle35.Run SubmissionWave32

local instance decAt (a b c : ℕ) : Decidable (DirectedAt a b c) := by
  unfold DirectedAt
  infer_instance

local instance decRound (a b c : ℕ) : Decidable (Rounded a b c) := by
  unfold Rounded
  infer_instance

def fresh (x : Row) :=
  decide (cap x.a x.b x.hi = x.hi ∧ ¬Base x.a x.b x.hi ∧ ¬DirectedAt x.a x.b x.hi)

def extra (x : Row) :=
  let a := x.a
  let b := x.b
  let c := x.hi
  let r := expected a b c
  fresh x && decide (¬Rounded a b c ∧ ¬RibbonHit a b c r ∧ ¬RibbonHit b a c r ∧
    ¬Broad a b c r ∧ ¬Broad b a c r)

def menu (x : Row) := decide (x.q ∈ [1,2,3,4] ∧ x.u ∈ [1,2,3,4] ∧ x.m ∈ [0,1,2,3])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem bounded : rows.all menu = true := by decide +kernel

theorem new_terminal {x : Row} (hx : x∈rows) (hf : fresh x=true) :
    ¬Legacy x.a x.b x.hi ∧ check x.a x.b x.hi=true ∧
      ∀ c, x.lo≤c → c≤x.hi → GridSpan x.a x.b c (expected x.a x.b c) := by
  have hg : Good x := of_decide_eq_true (List.all_eq_true.mp accepted x hx)
  obtain ⟨_,_,_,_,_,hl,_,_,_,_,_,_,_,ht⟩ := hg
  obtain ⟨hs,hr,_⟩ := all_intervals hx hl le_rfl
  refine ⟨?_,?_,fun _ h k => (all_intervals hx h k).2.2⟩
  · simp only [fresh,decide_eq_true_eq] at hf
    obtain ⟨he,hb,hd⟩ := hf
    rintro (h|h|h)
    · exact hb (.inl h)
    · exact hb (.inr h)
    obtain ⟨t,hl',hu,hq⟩ := (lift_iff_interval hs _).mp h
    change t≤cap x.a x.b x.hi at hu
    rw [he] at hu
    rw [Nat.le_antisymm hu hl'] at hq
    exact hd hq
  · apply (check_iff hs).mpr
    refine .inr ⟨x.hi,le_rfl,rfl,?_⟩
    have h : Bonus x.a x.b x.hi := by
      unfold Bonus
      rw [hr]
      have ok := List.all_eq_true.mp bounded _ hx
      simp only [menu,decide_eq_true_eq] at ok
      exact .inl (.inl (.inr ⟨x.q,ok.1,x.u,ok.2.1,x.m,ok.2.2,ht⟩))
    exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

def metrics (p : Row → Bool) :=
  let f := rows.filter p
  (f.length,(f.map (fun x => x.hi-x.lo+1)).sum)

#print axioms new_terminal
#eval ("old gate misses, row count and associated lengths", metrics fresh)
#eval ("old gate + rounded/ribbons miss, same", metrics extra)
#eval ("check at regression entries", check 13 13 111, check 13 39 410, check 18 20 26)
end RectangularH3.Middle36.Audit
