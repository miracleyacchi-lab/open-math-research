import EarlyTwoClassRound103

/-! A uniform reserve in class two, followed by the existing simultaneous
proportional rounding theorem. All comparisons use integers; the bounds
zlo, zhi are scaled by the number of receivers. No pointwise mask is used. -/

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

private theorem unscale_quota107 {a z lo hi n t l u k d : ℕ}
    (ha : 0<a) (hl : lo ≤ a*z) (hh : a*z ≤ hi)
    (h₁ : l*(a*t) ≤ n*lo+k*(a*t))
    (h₂ : n*hi+d*(a*t) ≤ u*(a*t)) :
    l*t ≤ n*z+k*t ∧ n*z+d*t ≤ u*t := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = l*(a*t) := by ac_rfl
      _ ≤ n*lo+k*(a*t) := h₁
      _ ≤ n*(a*z)+k*(a*t) := Nat.add_le_add_right (Nat.mul_le_mul_left n hl) _
      _ = _ := by rw [Nat.mul_add a]; congr 1 <;> ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = n*(a*z)+d*(a*t) := by rw [Nat.mul_add a]; congr 1 <;> ac_rfl
      _ ≤ n*hi+d*(a*t) := Nat.add_le_add_right (Nat.mul_le_mul_left n hh) _
      _ ≤ u*(a*t) := h₂
      _ = _ := by ac_rfl

/-- k=0 recovers ordinary proportional rounding. A positive reserve is
subtracted at every receiver *before* rounding, so it does not change the
class totals or the physical demand. In particular, lower bounds on class
two can be enforced without prescribing any floor/ceiling choices. -/
theorem third_reserve_quotas107 {a N₁ N₂ k V T zlo zhi U₁ U₂ : ℕ}
    (ha : 0<a) (Z : Fin a → ℕ)
    (hZ : (∑ g,Z g) = N₁+2*N₂)
    (hl : ∀ g, zlo+2*k*a ≤ a*Z g)
    (hh : ∀ g, a*Z g ≤ zhi+2*k*a)
    (hk : k≤10) (hV : V+k*a=N₂) (hT : N₁+2*V=T) (ht : 0<T)
    (hq₁ : 7*(a*T) ≤ N₁*zlo) (hq₂ : 10*(a*T) ≤ V*zlo+k*(a*T))
    (hu₁ : N₁*zhi+a*T ≤ U₁*(a*T)) (hu₂ : V*zhi+k*(a*T) ≤ U₂*(a*T)) :
    ∃ Q₁ Q₂ : Fin a → ℕ, (∑ g,Q₁ g)=N₁ ∧ (∑ g,Q₂ g)=N₂ ∧ ∀ g,
      Q₁ g+2*Q₂ g=Z g ∧ 6≤Q₁ g ∧ 10≤Q₂ g ∧ Q₁ g≤U₁ ∧ Q₂ g≤U₂ := by
  let W (g : Fin a) := Z g - 2*k
  have hw (g : Fin a) : W g+2*k=Z g := by
    apply Nat.sub_add_cancel
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [Nat.mul_comm (Z g)]
    have hh' := hl g
    omega
  have hwt : (∑ g,W g)=T := by
    have h : (∑ g, (W g+2*k)) = ∑ g,Z g := Finset.sum_congr rfl (fun g _ => hw g)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,show a*(2*k) = 2*(k*a) by ac_rfl,hZ] at h
    omega
  have hwbound (g : Fin a) : zlo ≤ a*W g ∧ a*W g ≤ zhi := by
    have h := hl g
    have h' := hh g
    rw [← hw g, Nat.mul_add, Nat.mul_comm a (2*k)] at h h'
    omega
  have b₁ (g : Fin a) : 7*T ≤ N₁*W g ∧ N₁*W g + T ≤ U₁*T := by
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] using
      unscale_quota107 (n:=N₁) (k:=0) (d:=1) (l:=7) (t:=T) (u:=U₁)
        ha (hwbound g).1 (hwbound g).2 (by simpa only [Nat.zero_mul,Nat.add_zero] using hq₁)
        (by simpa only [Nat.one_mul] using hu₁)
  have b₂ (g : Fin a) : 10*T ≤ V*W g+k*T ∧ V*W g+k*T ≤ U₂*T :=
    unscale_quota107 ha (hwbound g).1 (hwbound g).2 hq₂ hu₂
  obtain ⟨Q₁,Q₂,h₁,h₂,hQ⟩ := proportional_two_class_rounding103 W N₁ V T ht hT hwt
    (fun g => by have h := (b₁ g).1; omega)
  refine ⟨Q₁,fun g => Q₂ g+k,h₁,?_,fun g => ?_⟩
  · rw [Finset.sum_add_distrib,h₂,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,Nat.mul_comm a k,hV]
  change Q₁ g+2*(Q₂ g+k)=Z g ∧ 6≤Q₁ g ∧ 10≤Q₂ g+k ∧ Q₁ g≤U₁ ∧ Q₂ g+k≤U₂
  obtain ⟨hs,_,_,h₂lo,h₂hi,h₁lo,h₁hi⟩ := hQ g
  obtain ⟨l₁,u₁⟩ := b₁ g
  obtain ⟨l₂,u₂⟩ := b₂ g
  rw [Nat.mul_add,Nat.mul_comm T 2] at h₁lo
  rw [Nat.mul_add,Nat.mul_one] at h₂lo
  refine ⟨by have := hw g; omega,?_,?_,?_,?_⟩
  · by_contra! hbad
    have hc := Nat.mul_le_mul_right T (show Q₁ g ≤ 5 by omega)
    rw [Nat.mul_comm (Q₁ g)] at hc
    omega
  · have h₀ : (10-k)*T ≤ V*W g := by
      rw [Nat.sub_mul]
      omega
    have h₁' : 10-k ≤ Q₂ g := by
      by_contra! hbad
      have hc := Nat.mul_le_mul_right T (show Q₂ g+1 ≤ 10-k by omega)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (Q₂ g)] at hc
      omega
    exact (Nat.sub_add_cancel hk).symm.le.trans (Nat.add_le_add_right h₁' k)
  · by_contra! hbad
    have hc := Nat.mul_le_mul_right T (show U₁+1 ≤ Q₁ g by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (Q₁ g)] at hc
    omega
  · by_contra! hbad
    have hc := Nat.mul_le_mul_right T (show U₂+1 ≤ Q₂ g+k by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_comm (Q₂ g)] at hc
    omega

#print axioms third_reserve_quotas107
end RectangularH3.EarlyTransport46
