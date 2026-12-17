import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-! Integer part of the last BOUNDARY step. For subspaces whose rank
function depends only on the number of chosen groups, submodularity
implies the displayed discrete concavity. This turns total rank n into
all Rado inequalities; it does not assert the geometric symmetry. -/
namespace RectangularH3.OddBoundary137

/-- A nondecreasing discrete-concave cardinality rank of total n satisfies
the full cardinality Hall bound, at all subset sizes at once. -/
theorem card_rank_hall {n : ℕ} {d : ℕ→ℕ}
    (hm : ∀ j, j<n → d j ≤ d (j+1))
    (hc : ∀ j, j+1<n → d (j+2)+d j ≤ 2*d (j+1))
    (ht : d n=n) : ∀ j, j≤n→j≤d j := by
  classical
  by_contra! h
  have hbad : ∃ j, j≤n ∧ d j<j := by
    obtain ⟨j,hj,hd⟩ := h
    exact ⟨j,hj,hd⟩
  let j := Nat.find hbad
  have hj : j≤n ∧ d j<j := Nat.find_spec hbad
  have hjpos : 0<j := by omega
  have hprev : j-1≤d (j-1) := by
    by_contra! hh
    have hmin := Nat.find_min' hbad (show j-1≤n ∧ d (j-1)<j-1 from ⟨by omega,hh⟩)
    change j ≤ j-1 at hmin
    omega
  have hflat : d j=d (j-1) := by
    have hmon := hm (j-1) (by omega)
    rw [show j-1+1=j by omega] at hmon
    omega
  have hpropagate : ∀ s, j+s≤n → d (j+s-1)=d (j-1) ∧ d (j+s)=d (j-1) := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨by simp, by simpa using hflat⟩
    | succ s ih =>
      intro hs
      have htop : j+s<n := by omega
      have hlower := hm (j+s) htop
      rw [Nat.add_assoc] at hlower
      have hup := hc (j+s-1) (by omega)
      rw [show j+s-1+2=j+(s+1) by omega,show j+s-1+1=j+s by omega] at hup
      obtain ⟨hp,he⟩ := ih (by omega)
      refine ⟨?_,?_⟩
      · rw [show j+(s+1)-1=j+s by omega]
        exact he
      · omega
  have ha := (hpropagate (n-j) (by omega)).2
  rw [show j+(n-j)=n by omega,ht] at ha
  omega

#print axioms card_rank_hall
end RectangularH3.OddBoundary137
