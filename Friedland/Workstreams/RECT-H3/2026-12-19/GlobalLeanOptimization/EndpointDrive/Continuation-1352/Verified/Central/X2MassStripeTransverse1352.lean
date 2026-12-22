import X2SameMarkerMassStripe1352
import X2SlopeLabelOrbit0113

namespace RectangularH3.X2
open Module Submodule
variable {k F D R : Type*} [Field k] [Fintype D] [Fintype R] [DecidableEq F]

/-- The exact same coefficient rows as the stripe: distinct primaries, paired
secondaries distinct on W′, and possibly shared anchor in the complement.
The complement drops out at its primary coordinates before any shared
secondary is read. -/
theorem mass_stripe_transverse1352
    (a : D ⊕ R ↪ F) (b : D ⊕ R → F) (hb : ∀ m,b m ∉ Set.range a)
    (hpair : Function.Injective (b ∘ Sum.inl : D → F))
    (d₀ d₁ : F → k) (hn : ∀ m,d₀ (a m)≠0)
    (hc : ∀ r : D,
      d₀ (a (.inl r))*d₁ (b (.inl r)) ≠ d₁ (a (.inl r))*d₀ (b (.inl r))) :
    Disjoint
      ((Submodule.span k (Set.range (massStripeW1352 a b))).map (coordinateDiagonal d₀))
      ((Submodule.span k (Set.range (fun r : D => massStripeW1352 a b (.inl r)))).map
        (coordinateDiagonal d₁)) := by
  classical
  let w := massStripeW1352 (k:=k) a b
  have hp (m n : D⊕R) : w m (a n) = if m=n then 1 else 0 := by
    have hb' : a n ≠ b m := fun e => hb m ⟨n,e⟩
    simp [w,massStripeW1352,Pi.single_apply,hb',a.injective.eq_iff,eq_comm]
  have hq (m n : D) : w (.inl m) (b (.inl n)) = if m=n then -1 else 0 := by
    have hn' : b (.inl n) ≠ a (.inl m) := fun e => hb (.inl n) ⟨.inl m,e.symm⟩
    have he : b (.inl n)=b (.inl m) ↔ n=m := hpair.eq_iff
    simp [w,massStripeW1352,Pi.single_apply,hn',he,eq_comm]
    split <;> simp
  have hread (x : D⊕R → k) (n : D⊕R) :
      ((Fintype.linearCombination k w) x) (a n) = x n := by
    simp [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp]
  have hread' (x : D → k) (n : D⊕R) :
      ((Fintype.linearCombination k (fun r : D => w (.inl r))) x) (a n) =
        Sum.elim x (fun _ => 0) n := by
    cases n <;> simp [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp]
  have hreadq (x : D → k) (n : D) :
      ((Fintype.linearCombination k (fun r : D => w (.inl r))) x) (b (.inl n)) = -x n := by
    simp only [Fintype.linearCombination_apply, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hq]
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  apply Submodule.disjoint_def.mpr
  intro v hv₀ hv₁
  obtain ⟨u₀,hu₀,he₀⟩ := hv₀
  obtain ⟨u₁,hu₁,he₁⟩ := hv₁
  change u₀ ∈ Submodule.span k (Set.range w) at hu₀
  change u₁ ∈ Submodule.span k (Set.range (fun r : D => w (.inl r))) at hu₁
  rw [← Fintype.range_linearCombination] at hu₀ hu₁
  obtain ⟨x,hx⟩ := hu₀
  obtain ⟨y,hy⟩ := hu₁
  subst u₀
  subst u₁
  have he := he₀.trans he₁.symm
  have ha (n : D⊕R) : d₀ (a n)*x n = d₁ (a n)*Sum.elim y (fun _ => 0) n := by
    have hh := congrFun he (a n)
    change d₀ (a n)*((Fintype.linearCombination k w) x) (a n) =
      d₁ (a n)*((Fintype.linearCombination k (fun r : D => w (.inl r))) y) (a n) at hh
    rwa [hread,hread'] at hh
  have hzero (r : R) : x (.inr r)=0 := by
    have H := ha (.inr r)
    simp only [Sum.elim_inr,mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (hn _)
  have hxQ (r : D) : ((Fintype.linearCombination k w) x) (b (.inl r)) = -x (.inl r) := by
    rw [← hreadq (fun m => x (.inl m)) r]
    simp [Fintype.linearCombination_apply,Fintype.sum_sum_type,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply,hzero]
  have hy0 (r : D) : y r=0 := by
    have H := congrFun he (b (.inl r))
    change d₀ (b (.inl r))*((Fintype.linearCombination k w) x) (b (.inl r)) =
      d₁ (b (.inl r))*((Fintype.linearCombination k (fun r : D => w (.inl r))) y) (b (.inl r)) at H
    rw [hxQ,hreadq,mul_neg,mul_neg,neg_inj] at H
    have H' := ha (.inl r)
    simp only [Sum.elim_inl] at H'
    have hcross : (d₀ (a (.inl r))*d₁ (b (.inl r)) -
        d₁ (a (.inl r))*d₀ (b (.inl r)))*y r=0 := by
      calc
        _ = d₀ (a (.inl r))*(d₁ (b (.inl r))*y r) -
            d₀ (b (.inl r))*(d₁ (a (.inl r))*y r) := by ring
        _ = 0 := by rw [← H,← H']; ring
    exact (mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr (hc r))
  have hyz : y = 0 := funext hy0
  rw [← he₁,hyz,map_zero,map_zero]

#print axioms mass_stripe_transverse1352
end RectangularH3.X2
