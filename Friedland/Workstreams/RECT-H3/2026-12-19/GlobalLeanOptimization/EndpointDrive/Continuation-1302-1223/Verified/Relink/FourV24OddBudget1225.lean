import FourV24Budget1225

/-! Parameter accounting for FOUR. The second1225 ordinary capacity is
automatic when the first holds. Outside it, derive all paired budgets
without postulating a lower bound on the slack. -/
namespace RectangularH3.Four.V24
open scoped Nat
variable {b c m k D l : ℕ}

theorem at_ceiling1225 (b c : ℕ) :
    4*b*c≤(b+c+2)*expected 4 b c := by
  unfold expected
  rw [show 4+b+c-2=b+c+2 by omega]
  exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<b+c+2)).mp le_rfl

theorem odd_parameters1225 (hs : Strict 4 b c) (hc : b+4≤c)
    (he : expected 4 b c=2*m+1) :
    ∃ D k l : ℕ, b=k+D+1 ∧ m=b+D ∧ c=m+1+l ∧ 0<D ∧ D+2≤k ∧ D+2≤l ∧ l≤m := by
  have hb := hs.ordered₁
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rank_bounds1225 b c hb (by omega) (Nat.le_of_lt hs.upper)
  have ht : b<m := by
    by_contra! hn
    have hh := at_ceiling1225 b c
    rw [he,show m=b by omega] at hh
    let d := c-b-4
    have hd : c=b+4+d := by unfold d;omega
    rw [hd] at hh
    nlinarith [Nat.mul_le_mul_right d hb]
  refine ⟨m-b,b-(m-b)-1,c-(m+1),?_⟩
  omega

theorem second1225 (hb : b=k+D+1) (hm : m=b+D)
    (hk : D+2≤k) (h : k*l≤(D+2)*m) :
    (k+1)*(l+1)≤(D+3)*(m+1) := by
  have hl : l≤3*D+3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<k by omega)
    rw [hm,hb] at h
    nlinarith [Nat.mul_le_mul_right (2*D+1) hk]
  rw [hm,hb] at h ⊢
  nlinarith

def Paired1225 (b c : ℕ) : Prop :=
  ∃ D k l δ : ℕ,
    b=k+D+1 ∧ c=b+D+1+l ∧ expected 4 b c=2*(b+D)+1 ∧
    0<δ ∧ δ≤D ∧ D+3≤k ∧ D+3≤l ∧ l<b+D ∧
    k*l=(b+D)*(D+2)+δ ∧ 2*δ+l≤3*D+3 ∧
    (k+1)*(l+1)+δ≤(D+3)*(b+D+1)

theorem paired_of_gap1225 (hb : b=k+D+1) (hm : m=b+D) (hc : c=m+1+l)
    (he : expected 4 b c=2*m+1) (hk : D+2≤k) (hl : l≤m)
    (h : (D+2)*m<k*l) : Paired1225 b c := by
  let δ := k*l-(D+2)*m
  have hδ : 0<δ := by unfold δ;omega
  have hg : k*l=m*(D+2)+δ := by rw [Nat.mul_comm m];unfold δ;omega
  have hu : D+3≤k := by
    by_contra! hn
    exact (not_le_of_gt h) (Nat.mul_le_mul (by omega) hl)
  have hv : D+3≤l := by
    by_contra! hn
    exact (not_le_of_gt h) ((Nat.mul_le_mul (by omega : k≤m) (by omega : l≤D+2)).trans
      (Nat.mul_comm m (D+2)).le)
  have hw : 2*δ+l≤3*D+3 := by
    have hx := at_ceiling1225 b c
    rw [he,hc,hm,hb] at hx
    rw [hm,hb] at hg
    nlinarith
  refine ⟨D,k,l,δ,hb,by omega,by omega,hδ,by omega,hu,hv,by omega,by rw [←hm];exact hg,hw,?_⟩
  rw [hm,hb] at hg
  rw [hb]
  nlinarith

#print axioms odd_parameters1225
#print axioms second1225
#print axioms paired_of_gap1225
end RectangularH3.Four.V24

