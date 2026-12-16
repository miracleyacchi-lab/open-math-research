import SteinerHeadBudget26
import BoseGrid25

namespace RectangularH3.ShortPencil.Steiner

/-- The largest feasible head among the 6n+1 and 6n+3 classes, accounting
for both owner capacity and remaining local labels. -/
def AllSteinerGate (a b c r : ℕ) : Prop :=
  3≤skolemCap a b c r ∧ 3*(a*b)≤3*r+optimalHead (skolemCap a b c r)*L a b

def AllSteinerCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  AllSteinerGate a b c r ∨ AllSteinerGate a c b r ∨ AllSteinerGate b c a r

instance (a b c r : ℕ) : Decidable (AllSteinerGate a b c r) := by unfold AllSteinerGate; infer_instance

instance (a b c : ℕ) : Decidable (AllSteinerCertified a b c) := by unfold AllSteinerCertified; infer_instance

theorem all_steiner_gate_iff {a b c r : ℕ} :
    AllSteinerGate a b c r ↔ ∃ t, AdmissibleHead t ∧
      t≤a ∧ t≤b ∧ catalogSlices c*t≤r ∧ 3*(a*b)≤3*r+t*L a b := by
  unfold AllSteinerGate
  rw [optimal_budget]
  simp only [skolem_cap_iff]
  constructor
  · rintro ⟨t,⟨ha,hb,hm⟩,h₁,h₂⟩
    exact ⟨t,h₁,ha,hb,hm,h₂⟩
  · rintro ⟨t,h₁,ha,hb,hm,h₂⟩
    exact ⟨t,⟨ha,hb,hm⟩,h₁,h₂⟩

theorem all_steiner_gate_grid {a b c r : ℕ} (h : AllSteinerGate a b c r) : GridSpan a b c r := by
  obtain ⟨t,ht,ha,hb,hm,hcost⟩ := all_steiner_gate_iff.mp h
  rcases (admissible_head_iff t).mp ht with ⟨n,hn,rfl⟩|⟨n,rfl⟩
  · exact skolem_grid hn ⟨by simpa [catalogHead,show 3*(2*n)=6*n by omega] using ha,
      by simpa [catalogHead,show 3*(2*n)=6*n by omega] using hb,
      by simpa [catalogHead,show 3*(2*n)=6*n by omega] using hm,
      by simpa [catalogHead,show 3*(2*n)=6*n by omega] using hcost⟩
  · have e : 3*(2*n+1)=6*n+3 := by omega
    apply Bose.grid_head (n:=n) <;> rwa [e]

theorem all_steiner_certified_grid {a b c : ℕ} (h : AllSteinerCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact all_steiner_gate_grid h
  · exact Boundary.Matching.swap_last (all_steiner_gate_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (all_steiner_gate_grid h))

theorem all_steiner_of_skolem {a b c r : ℕ} (h : SkolemGate a b c r) :
    AllSteinerGate a b c r := by
  obtain ⟨n,hn,hg⟩ := skolem_gate_optimal.mp h
  change ResolvedGate (2*n) a b c r at hg
  obtain ⟨ha,hb,hm,hcost⟩ := hg
  have e : catalogHead (2*n)=6*n+1 := by unfold catalogHead; omega
  rw [e] at ha hb hm hcost
  exact all_steiner_gate_iff.mpr ⟨_,(admissible_head_iff _).mpr (.inl ⟨n,hn,rfl⟩),ha,hb,hm,hcost⟩

#print axioms all_steiner_gate_iff
#print axioms all_steiner_certified_grid
end RectangularH3.ShortPencil.Steiner
