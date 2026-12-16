import MixedOptimal27
import SteinerRounding27

namespace RectangularH3.ShortPencil.Steiner
open scoped Nat

theorem optimal_of_bose_gate {a b c r : ℕ}
    (h : Bose.MixedPlaneGate a b c r) : MixedOptimalGate a b c r := by
  obtain ⟨hab,u,v,t,n,hc,ht,hta,hn,hmark,hpair,htriple⟩ := h
  have hl : 0<L a b := by unfold L; omega
  have hq : AdmissibleHead (3*(2*n+1)) := by unfold AdmissibleHead; omega
  refine ⟨hab,hl,(optimized_mix_budget_iff hl).mpr
    ⟨u,v,t,3*(2*n+1),hc,ht,hta,hq,hn,hmark,?_,?_⟩⟩ <;>
    rw [Nat.mul_sub_left_distrib] <;> omega

theorem optimal_of_bose_certified {a b c : ℕ}
    (h : Bose.MixedPlaneCertified a b c) : MixedOptimalCertified a b c := by
  rcases h with h|h|h
  · exact .inl (optimal_of_bose_gate h)
  · exact .inr (.inl (optimal_of_bose_gate h))
  · exact .inr (.inr (optimal_of_bose_gate h))

/-- No post-hoc projection. Fractional owner budget suffices in all
residue classes: three-planes are mixed with at most two two-planes. -/
theorem unpadded_head_gate {a b c r q : ℕ} (hab : a≤b)
    (hc : c≠1) (hq : AdmissibleHead q) (hq₀ : 7≤q) (hqa : q≤a)
    (he : 3*(a*b)≤3*r+q*L a b) (hr : c*q≤3*r) :
    MixedOptimalGate a b c r := by
  have hl : 0<L a b := by unfold L; omega
  exact ⟨hab,hl,unpadded_head_budget hl hc hq hq₀ hqa
    (by rw [Nat.mul_sub_left_distrib]; omega) hr⟩

theorem unpadded_head_grid {a b c r q : ℕ} (hab : a≤b)
    (hc : c≠1) (hq : AdmissibleHead q) (hq₀ : 7≤q) (hqa : q≤a)
    (he : 3*(a*b)≤3*r+q*L a b) (hr : c*q≤3*r) : GridSpan a b c r :=
  mixed_optimal_grid (unpadded_head_gate hab hc hq hq₀ hqa he hr)

theorem expected_between_thirds {a b c q : ℕ} (h0 : 2<a+b)
    (he : 3*(a*b)=q*(L a b+c)) :
    c*q≤3*expected a b c ∧ 3*expected a b c≤c*q+2 := by
  have hd : 0<L a b+c := by unfold L; omega
  have hh : a+b+c-2=L a b+c := by unfold L; omega
  have h : 3*(a*b*c)=(L a b+c)*(c*q) := by
    rw [←Nat.mul_assoc,he]; ring
  unfold expected
  rw [hh]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [←h,Nat.mul_left_comm (L a b+c) 3]
    exact Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul hd).mp le_rfl)
  · have hup : a*b*c ⌈/⌉ (L a b+c)≤(c*q+2)/3 := by
      rw [ceilDiv_le_iff_le_mul hd]
      apply Nat.le_of_mul_le_mul_left _ (show 0<3 by omega)
      rw [h,Nat.mul_left_comm 3 (L a b+c)]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Every admissible head solving the rational center equation gives an
actual grid witness at the correct ceiling, including the nonperfect cases. -/
theorem aligned_grid {a b c q : ℕ} (hab : a≤b)
    (hc : c≠1) (hq : AdmissibleHead q) (hq₀ : 7≤q) (hqa : q≤a)
    (he : 3*(a*b)=q*(L a b+c)) :
    MixedOptimalCertified a b c ∧ GridSpan a b c (expected a b c) := by
  have h := (expected_between_thirds (by omega : 2<a+b) he).1
  have hcost : 3*(a*b)≤3*expected a b c+q*L a b := by
    rw [Nat.mul_add,Nat.mul_comm q c] at he
    omega
  have hg := unpadded_head_gate hab hc hq hq₀ hqa hcost h
  exact ⟨.inl hg,mixed_optimal_grid hg⟩

#print axioms optimal_of_bose_certified
#print axioms unpadded_head_grid
#print axioms expected_between_thirds
#print axioms aligned_grid
end RectangularH3.ShortPencil.Steiner
