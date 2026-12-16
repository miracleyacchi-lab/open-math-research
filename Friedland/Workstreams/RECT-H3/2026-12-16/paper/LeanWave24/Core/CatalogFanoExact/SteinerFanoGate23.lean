import SteinerFanoPowers23
import Mathlib.Data.Nat.Log

namespace RectangularH3.ShortPencil.Steiner

def fanoCap (a b c r : ℕ) := min a (min b (r / catalogSlices c))

def fanoChosen (a b c r : ℕ) := sevenS (Nat.log 7 (fanoCap a b c r)-1)

def FanoGate (a b c r : ℕ) : Prop :=
  0<c ∧ 7≤fanoCap a b c r ∧ CatalogGate (fanoChosen a b c r) a b c r

def FanoCertified (a b c : ℕ) : Prop :=
  let r := expected a b c
  FanoGate a b c r ∨ FanoGate a c b r ∨ FanoGate b c a r

instance (a b c r : ℕ) : Decidable (FanoGate a b c r) := by unfold FanoGate; infer_instance

instance (a b c : ℕ) : Decidable (FanoCertified a b c) := by unfold FanoCertified; infer_instance

theorem fano_gate_grid {a b c r : ℕ} (h : FanoGate a b c r) : GridSpan a b c r :=
  seven_gate_grid h.2.2

theorem fano_certified_grid {a b c : ℕ} (h : FanoCertified a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h
  · exact fano_gate_grid h
  · exact Boundary.Matching.swap_last (fano_gate_grid h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (fano_gate_grid h))

/-- At this sufficient construction's budget the largest admissible
Fano power dominates every smaller one, since both residues are unchanged. -/
theorem fano_gate_optimal {a b c r : ℕ} :
    FanoGate a b c r ↔ 0<c ∧ ∃ k, CatalogGate (sevenS k) a b c r := by
  constructor
  · intro h
    exact ⟨h.1,_,h.2.2⟩
  · rintro ⟨hc,k,h⟩
    let cap := fanoCap a b c r
    let n := catalogSlices c
    let j := Nat.log 7 cap
    let s := sevenS k
    let T := 3*s+1
    let s' := sevenS (j-1)
    let T' := 3*s'+1
    have hN : n>0 := by dsimp [n,catalogSlices]; omega
    obtain ⟨ha,hb,hmark,H⟩ := h
    change T≤a at ha
    change T≤b at hb
    change n*T≤r at hmark
    have hcap : T≤cap := le_min ha (le_min hb ((Nat.le_div_iff_mul_le hN).2 (by rwa [Nat.mul_comm])))
    have hT : 7^(k+1)=T := seven_order k
    have h7 : 7≤cap := by
      have H₀ : 7^1≤7^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (by simpa only [pow_one,hT] using H₀ : 7≤T).trans hcap
    have hJ : k+1≤j := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (hT ▸ hcap)
    have hT' : 7^j=T' := by
      dsimp only [T',s']
      rw [←seven_order,show j-1+1=j by omega]
    have hcap' : T'≤cap := by
      rw [←hT']
      exact (Nat.le_log_iff_pow_le (by decide) (by omega)).1 (le_refl j)
    have hle : T≤T' := by
      rw [←hT,←hT']
      exact Nat.pow_le_pow_right (by decide) hJ
    have ha' : T'≤a := hcap'.trans (min_le_left _ _)
    have hb' : T'≤b := hcap'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmark' : n*T'≤r := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hN).mp (hcap'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have ap : (a-T)%3=(a-T')%3 := by dsimp [T,T']; omega
    have bp : (b-T)%3=(b-T')%3 := by dsimp [T,T']; omega
    change 3*(a*b)+(if (a-T)%3+(b-T)%3≤2 then 0 else (a-T)%3+(b-T)%3)≤3*r+T*L a b at H
    rw [ap,bp] at H
    refine ⟨hc,h7,ha',hb',hmark',?_⟩
    exact H.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)

#print axioms fano_certified_grid
#print axioms fano_gate_optimal
end RectangularH3.ShortPencil.Steiner
