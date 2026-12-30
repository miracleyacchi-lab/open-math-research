import FAV24Monomial2039

open Filter Topology
namespace RectangularH3.FA2039S
noncomputable section

/-- The literal §7.34 two-parameter chart, specialized by τ=t^N,ρ=t.
Indices are paper ordinals (1-based); the group center exponent is added
uniformly later and cancels inside each group. -/
def mainSlope2039 (N P q k j : ℕ) := N*P*q+(k-j)
def mainVel2039 (N q j : ℕ) := N*(q+1)+j
def tailSlope2039 (N P q h : ℕ) := N*P*(q-h)
def tailVel2039 (N h : ℕ) := N*h

/-- Exact relative exponent accounting for arbitrary main length k. -/
lemma mainPairSums2039 (N P q k j u : ℕ) (hj : j≤k) (hu : u≤k) :
    min (mainVel2039 N q j) (mainVel2039 N q u)+max j u=N*(q+1)+j+u ∧
    min (mainSlope2039 N P q k j) (mainSlope2039 N P q k u)+max j u=N*P*q+k := by
  unfold mainVel2039 mainSlope2039
  by_cases h : j≤u
  · have h₁ : N*(q+1)+j≤N*(q+1)+u := by omega
    have h₂ : N*P*q+(k-u)≤N*P*q+(k-j) := by omega
    rw [min_eq_left h₁,min_eq_right h₂,max_eq_right h]
    omega
  · have h₁ : N*(q+1)+u≤N*(q+1)+j := by omega
    have h₂ : N*P*q+(k-j)≤N*P*q+(k-u) := by omega
    rw [min_eq_right h₁,min_eq_left h₂,max_eq_left (by omega : u≤j)]
    omega

/-- The smallest selected d main ordinals dominate every unselected
main ordinal at the same evaluation. This is the strict exponent
inequality used for the whole kernel column normalization. -/
theorem laterMainVanishing2039 (N P q k j j' u : ℕ) (hj : j≤k) (hj' : j'≤k)
    (hu : u≤k) (later : j<j') :
    min (mainVel2039 N q j) (mainVel2039 N q u)+
      min (mainSlope2039 N P q k j') (mainSlope2039 N P q k u) <
    min (mainSlope2039 N P q k j) (mainSlope2039 N P q k u)+
      min (mainVel2039 N q j') (mainVel2039 N q u) := by
  obtain ⟨a,b⟩ := mainPairSums2039 N P q k j u hj hu
  obtain ⟨c,d⟩ := mainPairSums2039 N P q k j' u hj' hu
  omega

lemma mixedPairMin2039 (N P q k j h : ℕ) (hN : 0<N) (hP : 0<P)
    (hh : 1≤h) (hq : h≤q) :
    min (mainVel2039 N q j) (tailVel2039 N h)=tailVel2039 N h ∧
    min (mainSlope2039 N P q k j) (tailSlope2039 N P q h)=tailSlope2039 N P q h := by
  unfold mainVel2039 tailVel2039 mainSlope2039 tailSlope2039
  have av := Nat.mul_lt_mul_of_pos_left (show h<q+1 by omega) hN
  have bv := Nat.mul_lt_mul_of_pos_left (show q-h<q by omega) (Nat.mul_pos hN hP)
  rw [min_eq_right (by omega),min_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

/-- Every terminal term is strictly later than every selected main term
at a main evaluation, when N>k and P>q. -/
theorem tailVanishingAtMain2039 (N P q k j u h : ℕ) (hN : k<N) (hP : q<P)
    (hj : j≤k) (hu : u≤k) (hh : 1≤h) (hq : h≤q) :
    min (mainVel2039 N q j) (mainVel2039 N q u)+
      min (tailSlope2039 N P q h) (mainSlope2039 N P q k u) <
    min (mainSlope2039 N P q k j) (mainSlope2039 N P q k u)+
      min (tailVel2039 N h) (mainVel2039 N q u) := by
  obtain ⟨av,bv⟩ := mainPairSums2039 N P q k j u hj hu
  obtain ⟨cv,dv⟩ := mixedPairMin2039 N P q k u h (by omega) (by omega) hh hq
  rw [Nat.min_comm (tailSlope2039 N P q h),dv,Nat.min_comm (tailVel2039 N h),cv]
  unfold tailSlope2039 tailVel2039
  have cash : q+2≤(P+1)*h := by
    have h := Nat.mul_le_mul_left (P+1) hh
    omega
  have hcash := Nat.mul_le_mul_left N cash
  have e1 : N*((P+1)*h)=N*P*h+N*h := by ring
  have e2 : N*(q+2)=N*(q+1)+N := by ring
  rw [e1,e2] at hcash
  have eq : N*P*(q-h)+N*P*h=N*P*q := by rw [←Nat.mul_add,Nat.sub_add_cancel hq]
  omega

lemma earlierTailMin2039 (N P q j h : ℕ) (hj : j≤h) (hh : h≤q) :
    min (tailVel2039 N j) (tailVel2039 N h)=tailVel2039 N j ∧
    min (tailSlope2039 N P q j) (tailSlope2039 N P q h)=tailSlope2039 N P q h := by
  unfold tailVel2039 tailSlope2039
  exact ⟨min_eq_left (Nat.mul_le_mul_left N hj),
    min_eq_right (Nat.mul_le_mul_left (N*P) (by omega))⟩

/-- An earlier terminal singleton strictly precedes every other later
terminal singleton and all main-combination columns, at the same
terminal evaluation. -/
theorem laterEarlierTailVanishing2039 (N P q j j' h : ℕ) (hN : 0<N)
    (later : j<j') (hj' : j'≤h) (hh : h≤q) :
    min (tailVel2039 N j) (tailVel2039 N h)+
      min (tailSlope2039 N P q j') (tailSlope2039 N P q h) <
    min (tailSlope2039 N P q j) (tailSlope2039 N P q h)+
      min (tailVel2039 N j') (tailVel2039 N h) := by
  obtain ⟨a,b⟩ := earlierTailMin2039 N P q j h (by omega) hh
  obtain ⟨c,d⟩ := earlierTailMin2039 N P q j' h hj' hh
  rw [a,b,c,d]
  unfold tailVel2039
  have := Nat.mul_lt_mul_of_pos_left later hN
  omega

/-- After all earlier selected coordinates vanish, the main terms have
one common exponent and later terminal terms vanish strictly. -/
theorem laterTerminalVanishing2039 (N P q h j : ℕ) (hN : 0<N) (hP : 0<P)
    (later : h<j) (hj : j≤q) :
    tailVel2039 N h + min (tailSlope2039 N P q j) (tailSlope2039 N P q h) <
    tailSlope2039 N P q h + min (tailVel2039 N j) (tailVel2039 N h) := by
  obtain ⟨a,b⟩ := earlierTailMin2039 N P q h j later.le hj
  rw [Nat.min_comm (tailSlope2039 N P q j),b,Nat.min_comm (tailVel2039 N j),a]
  unfold tailSlope2039
  have := Nat.mul_lt_mul_of_pos_left (show q-j<q-h by omega) (Nat.mul_pos hN hP)
  omega

/-- Distinct centers also keep the *actual* two slope marks distinct. -/
theorem cross_group_slopes_separate2039 {G : ℕ} (hG : 0<G) (β₁ β₂ : ℕ)
    (c₁ c₂ : ℂ) (hc : c₁≠c₂) :
    ∀ᶠ t:ℂ in 𝓝[≠] (0:ℂ), c₁+t^(G+β₁)≠c₂+t^(G+β₂) := by
  have hden : crossDen G β₁ β₂ c₁ c₂ 0≠0 := by
    rw [crossDen_zero hG]
    exact sub_ne_zero.mpr hc
  have evDen : ∀ᶠ t in 𝓝[≠] (0:ℂ), crossDen G β₁ β₂ c₁ c₂ t≠0 :=
    ((crossDen_cont G β₁ β₂ c₁ c₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hden
  filter_upwards [evDen] with t hd
  apply sub_ne_zero.mp
  have eq : (c₁+t^(G+β₁))-(c₂+t^(G+β₂))=crossDen G β₁ β₂ c₁ c₂ t := by
    unfold crossDen
    ring
  rwa [eq]

#print axioms laterMainVanishing2039
#print axioms tailVanishingAtMain2039
#print axioms mixedPairMin2039
#print axioms laterEarlierTailVanishing2039
#print axioms laterTerminalVanishing2039
#print axioms cross_group_slopes_separate2039
end
end RectangularH3.FA2039S
