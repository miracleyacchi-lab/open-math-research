import SkolemDesign25
import SteinerResolvedGate24

namespace RectangularH3.ShortPencil.Steiner

/-- No padding of matrix axes, no separate residue charge, and no
restriction on n beyond positivity. -/
theorem skolem_grid {n a b c r : ℕ} (hn : 0<n) (h : ResolvedGate (2*n) a b c r) :
    GridSpan a b c r := by
  obtain ⟨m,⟨D⟩⟩ := Skolem.design hn
  exact resolved_gate_grid (by omega) D h

def skolemCap (a b c r : ℕ) :=
  if catalogSlices c=0 then min a b else min a (min b (r / catalogSlices c))

def skolemChoice (a b c r : ℕ) := (skolemCap a b c r-1)/6

def SkolemGate (a b c r : ℕ) : Prop :=
  7≤skolemCap a b c r ∧ 3*(a*b)≤3*r+(6*skolemChoice a b c r+1)*L a b

def SkolemCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  SkolemGate a b c r ∨ SkolemGate a c b r ∨ SkolemGate b c a r

instance (a b c r : ℕ) : Decidable (SkolemGate a b c r) := by unfold SkolemGate; infer_instance

instance (a b c : ℕ) : Decidable (SkolemCertified a b c) := by unfold SkolemCertified; infer_instance

theorem skolem_cap_iff {a b c r t : ℕ} :
    t≤skolemCap a b c r ↔ t≤a ∧ t≤b ∧ catalogSlices c*t≤r := by
  by_cases h : catalogSlices c=0
  · rw [skolemCap,if_pos h,h,Nat.zero_mul]; omega
  · rw [skolemCap,if_neg h,Nat.mul_comm (catalogSlices c),
      ←Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    omega

theorem skolem_budget_iff {n a b c r : ℕ} :
    ResolvedGate (2*n) a b c r ↔
      6*n+1≤skolemCap a b c r ∧ 3*(a*b)≤3*r+(6*n+1)*L a b := by
  simp only [ResolvedGate,catalogHead,show 3*(2*n)=6*n by omega,skolem_cap_iff,and_assoc]

/-- For the resolved construction the largest feasible 6n+1 is optimal.
This is an equivalence of arithmetic tests, not a claim that every H3
witness must use this construction. -/
theorem skolem_gate_optimal {a b c r : ℕ} :
    SkolemGate a b c r ↔ ∃ n, 0<n ∧ ResolvedGate (2*n) a b c r := by
  constructor
  · rintro ⟨h,hcost⟩
    exact ⟨skolemChoice a b c r,by unfold skolemChoice; omega,
      skolem_budget_iff.mpr ⟨by unfold skolemChoice; omega,hcost⟩⟩
  · rintro ⟨n,hn,h⟩
    obtain ⟨hle,hcost⟩ := skolem_budget_iff.mp h
    have hd : 6*n+1≤6*skolemChoice a b c r+1 := by unfold skolemChoice; omega
    exact ⟨by omega,hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)⟩

theorem skolem_gate_grid {a b c r : ℕ} (h : SkolemGate a b c r) : GridSpan a b c r := by
  obtain ⟨n,hn,hg⟩ := skolem_gate_optimal.mp h
  exact skolem_grid hn hg

theorem skolem_certified_grid {a b c : ℕ} (h : SkolemCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact skolem_gate_grid h
  · exact Boundary.Matching.swap_last (skolem_gate_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (skolem_gate_grid h))

#print axioms skolem_gate_optimal
#print axioms skolem_certified_grid
end RectangularH3.ShortPencil.Steiner
