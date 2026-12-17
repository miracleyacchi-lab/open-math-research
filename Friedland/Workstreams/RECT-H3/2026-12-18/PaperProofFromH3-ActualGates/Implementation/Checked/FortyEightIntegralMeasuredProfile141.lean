import FortyEightActualProfileExit139

/-! Realize owner dimensions and profile bounds of a checked mixed row
from the integer rectangular format. No additional tensor sampling. -/
namespace RectangularH3.FortyEight
open Matrix Module Set Mixed
open scoped BigOperators
noncomputable section

def balancedOwnerDeficit141 (b E : ℕ) (j : Fin b) : ℕ :=
  E/b + if j.val<E%b then 1 else 0

private theorem balanced_owner_deficit_le141 {b E A : ℕ} (hb : 0<b)
    (h : E≤b*A) (j : Fin b) : balancedOwnerDeficit141 b E j≤A := by
  have hq := Nat.mod_add_div E b
  have hq' : E/b≤A := by
    by_contra! hn
    have hh := Nat.mul_lt_mul_of_pos_left hn hb
    omega
  unfold balancedOwnerDeficit141
  split
  · rename_i hrem
    by_contra! hn
    have he : A≤E/b := by omega
    have hh := Nat.mul_le_mul_left b he
    omega
  · omega

private theorem balanced_owner_deficit_sum141 {b E : ℕ} (hb : 0<b) :
    (∑ j : Fin b, balancedOwnerDeficit141 b E j)=E := by
  have hl := Nat.mod_lt E hb
  have hcard : (Finset.univ.filter (fun j : Fin b => j.val < E%b)).card=E%b := by
    refine Finset.card_eq_of_bijective (fun i hi => (⟨i,hi.trans hl⟩ : Fin b))
      ?_ ?_ ?_
    · intro j hj
      exact ⟨j.val,(Finset.mem_filter.mp hj).2,Fin.eta j _⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    · intro i j _ _ hij
      exact congrArg Fin.val hij
  unfold balancedOwnerDeficit141
  rw [Finset.sum_add_distrib,← Finset.card_filter, hcard]
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
  exact Nat.div_add_mod E b

/-- Any integral cap Q with E ≤ bQ gives the owner roster of the same
actual r labels; no balanced specialization is chosen independently of
these dimensions. -/
theorem balanced_owner_roster141 {a b E r q₀ Q : ℕ} (hb : 0<b)
    (hr : r+E=a*b) (hq₀ : q₀*b≤E) (hQ : E≤b*Q) :
    ∃ (m : Fin b → ℕ) (_ : Roster136 m ≃ Fin r),
      (∀ j, m j+q₀≤a) ∧ (∀ j, a-m j≤Q) := by
  let d := balancedOwnerDeficit141 b E
  let m (j : Fin b) := a-d j
  have hsumd : (∑ j, d j)=E := balanced_owner_deficit_sum141 hb
  have hd (j : Fin b) : d j≤a :=
    balanced_owner_deficit_le141 hb (by rw [Nat.mul_comm b a]; omega) j
  have hq (j : Fin b) : q₀≤d j :=
    (Nat.le_div_iff_mul_le hb).mpr hq₀ |>.trans (Nat.le_add_right _ _)
  have hm (j : Fin b) : m j+d j=a := Nat.sub_add_cancel (hd j)
  have hs : (∑ j, m j)+(∑ j, d j)=a*b := by
    rw [← Finset.sum_add_distrib]
    simp [hm,Nat.mul_comm]
  have hsum : (∑ j, m j)=r := by omega
  have hc : Fintype.card (Roster136 m)=Fintype.card (Fin r) := by
    simpa only [Roster136,Fintype.card_sigma,Fintype.card_fin] using hsum
  exact ⟨m,Fintype.equivOfCardEq hc,fun j => by have := hm j; have := hq j; omega,
    fun j => by
      have hh : a-m j=d j := by have := hm j; omega
      rw [hh]
      exact balanced_owner_deficit_le141 hb hQ j⟩

/-- The classifier's exact aspect and defect-ratio inequalities suffice
for both owner list capacity and the common real endpoint budget. -/
theorem rectangular_box_owner_bounds141 {a a₀ b E q₀ Q : ℕ}
    {x z p_lo p_hi QB : ℝ}
    (ha₀ : 2≤a₀) (ha : a₀≤a) (hx : 0<x) (hz : 0<z)
    (hbx : x*(a:ℝ)≤b) (hbz : (b:ℝ)≤z*a)
    (hlo : 0≤p_lo) (hhi : 0≤p_hi)
    (hE3 : 3*b≤E)
    (hElow : p_lo*((a:ℝ)+b-2)≤E) (hEhigh : (E:ℝ)≤p_hi*((a:ℝ)+b-2))
    (hq : (q₀:ℝ)≤max 3 (p_lo*(1+(1-2/(a₀:ℝ))/z)))
    (hQB : p_hi*(1+1/x)≤QB) (hQ : QB≤Q) :
    q₀*b≤E ∧ 0≤QB ∧ (E:ℝ)≤QB*b ∧ E≤b*Q := by
  have ha₂ : (2:ℝ)≤a₀ := by exact_mod_cast ha₀
  have haa : (a₀:ℝ)≤a := Nat.cast_le.mpr ha
  have ha' : 0<(a:ℝ) := by linarith
  have hb' := (mul_pos hx ha').trans_le hbx
  have hAz : 0<z*(a:ℝ) := mul_pos hz ha'
  have hu1 : ((a:ℝ)-2)/b≤1/x := by
    apply (div_le_div_iff₀ hb' hx).mpr
    nlinarith
  have hA : (1-2/(a₀:ℝ))/z≤((a:ℝ)-2)/b := by
    have hq : 0≤(a:ℝ)-2 := by linarith
    have hdiv : (2:ℝ)/(a:ℝ)≤2/(a₀:ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) haa
    calc
      _ ≤ (1-2/(a:ℝ))/z := div_le_div_of_nonneg_right (by linarith) hz.le
      _ = ((a:ℝ)-2)/(z*a) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hq hb' hbz
  have hlmul : (1+(1-2/(a₀:ℝ))/z)*(b:ℝ)≤(a:ℝ)+b-2 := by
    have hmul := (le_div_iff₀ hb').mp hA
    nlinarith
  have humul : (a:ℝ)+b-2≤(1+1/x)*(b:ℝ) := by
    have hmul := (div_le_iff₀ hb').mp hu1
    nlinarith
  have h1 : (p_lo*(1+(1-2/(a₀:ℝ))/z))*(b:ℝ)≤E := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlmul hlo).trans hElow
  have h2 : (3:ℝ)*(b:ℝ)≤E := by exact_mod_cast hE3
  have hqE : (q₀:ℝ)*(b:ℝ)≤E := by
    exact le_trans (mul_le_mul_of_nonneg_right hq hb'.le) (by
      rw [max_mul_of_nonneg _ _ hb'.le]
      exact max_le h2 h1)
  have hQB0 : 0≤QB := (mul_nonneg hhi (by positivity)).trans hQB
  have hEU : (E:ℝ)≤QB*b :=
    hEhigh.trans ((mul_le_mul_of_nonneg_left humul hhi).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hQB hb'.le))
  have hEQQ : (E:ℝ)≤(b:ℝ)*Q := calc
    (E:ℝ)≤QB*b := hEU
    _ ≤ (Q:ℝ)*b := mul_le_mul_of_nonneg_right hQ hb'.le
    _ = (b:ℝ)*Q := mul_comm _ _
  exact ⟨by exact_mod_cast hqE,hQB0,hEU,by exact_mod_cast hEQQ⟩

/-- The checked §4 mixed leaf excludes actual generic incidence using its
literal uniform budget. Balanced owner counts, integrality of the cut
capacity, sample bounds and the rank existence inequalities are derived;
only the geometric contact estimates and the row endpoint data are inputs. -/
theorem no_actual_integral_mixed_box141
    {I : Type*} [Finite I] {a a₀ a₁ b r n q₀ Q E u : ℕ}
    {x X p_lo p_hi h M k QB : ℝ} {c : MixedRow134}
    (hnb : n+1≤b)
    (ha₀ : 2≤a₀) (ha : a₀≤a) (ha₁ : a≤a₁) (hq₀ : 0<q₀)
    (hx : 0<x) (hX : 0<X) (hbx : x*(a:ℝ)≤b) (hbX : (b:ℝ)≤X*a)
    (hlo : 0≤p_lo) (hhi : 0≤p_hi) (hr : r+E=a*b) (hE3 : 3*b≤E)
    (hElow : p_lo*((a:ℝ)+b-2)≤E) (hEhigh : (E:ℝ)≤p_hi*((a:ℝ)+b-2))
    (hq : (q₀:ℝ)≤max 3 (p_lo*(1+(1-2/(a₀:ℝ))/X)))
    (hQB : p_hi*(1+1/x)≤QB) (hQB0 : QB≤a₀) (hQ : QB≤Q)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hk : 0≤k)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u)
    (hc : c ∈ allMixedRows134) (hn : c.n=n+1)
    (hcR : profileRho139 a₀ a₁ h u M k≤c.rho.val)
    (hcSize : 2*profileRho139 a₀ a₁ h u M k≤profileN139 a₀ x QB k)
    (hcT : c.T.val≤endpointT0134 (n+1) a₀ a₁
      ((lowChoices132 (n+1) q₀ a₀).card:ℝ)
      ((lowChoices132 n q₀ a₀).card:ℝ)
      (profileH139 h M x) (profileN139 a₀ x QB k))
    (hcC : endpointCost0134 (n+1) a₀ Q (profileH139 h M x)≤c.cost.val)
    (hcU : profileRight139 a₀ x h u M k≤c.right.val)
    (hcPi : c.pi.val≤1-(((n+1)*n:ℕ):ℝ)/(2*((a₀:ℝ)*x)))
    (H N ρ : I → ℕ) (m : I → ℝ) (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hProfile : ∀ i, 0<m i ∧ m i≤M*a ∧ (H i:ℝ)≤h*m i ∧
      ρ i=⌈((a:ℝ)-u-h)*m i+k*a⌉₊ ∧ N i+a+⌈k*(a:ℝ)⌉₊=r+u) :
    ¬ Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r+H i) (ρ i) ((((H i+ρ i)*(a+b-2)):ℕ):ℝ)
        (fun t j l => z (t,Sum.inr j)*z (t,Sum.inl l))
        (fun j l => z (outside i j,Sum.inl l))) := by
  have hb : 0<b := by omega
  have ha0 : 0<a₀ := by omega
  have ha0R : 0<(a₀:ℝ) := Nat.cast_pos.mpr ha0
  have haR : (a₀:ℝ)≤a := Nat.cast_le.mpr ha
  have ha1R : (a:ℝ)≤a₁ := Nat.cast_le.mpr ha₁
  have hal := ha0R.trans_le haR
  have hcoef : 0≤1-(h+(u:ℝ))/a₁ :=
    sub_nonneg.mpr ((div_le_one (hal.trans_le ha1R)).mpr ((hh0.trans_le
      (haR.trans ha1R)).le))
  have hUpperPos : 0≤profileRho139 a₀ a₁ h u M k := by
    unfold profileRho139
    exact add_nonneg (add_nonneg (mul_nonneg hcoef hM.le) (div_nonneg hk ha0R.le))
      (div_nonneg zero_le_one (sq_nonneg _))
  have hcN : 0≤profileN139 a₀ x QB k := le_trans (by linarith) hcSize
  obtain ⟨hqE,hQBPos,hEqB,hEQ⟩ := rectangular_box_owner_bounds141 ha₀ ha hx hX hbx hbX
    hlo hhi hE3 hElow hEhigh hq hQB hQ
  obtain ⟨roster,e,hm,hcap⟩ := balanced_owner_roster141 hb hr hqE hEQ
  let width : I → ℝ := fun _ => ((a+b-2 : ℕ) : ℝ)
  let budget : I → ℝ := fun i => ((((H i+ρ i)*(a+b-2)):ℕ):ℝ)
  have hGone := no_owner_actual_profile_catalog139 hb hnb roster e hm hcap
    ha0 ha ha₁ (le_rfl : q₀≤q₀) hq₀ hx hbx hh hh0 hM hk hQBPos hQB0 hEqB hr hstyle
    hc hn hcR hcN hcT hcC hcU hcPi H N ρ m width budget outside
  apply hGone
  intro i _ _
  obtain ⟨hmP,hm,hH,hρ,hN⟩ := hProfile i
  have hw : width i≤(a:ℝ)+b := by
    unfold width
    exact_mod_cast (Nat.sub_le (a+b) 2)
  have hp : budget i≤((H i:ℝ)+ρ i)*width i := by
    simp [width,budget]
  have hNab : N i≤a*b := by
    have hz := Fintype.card_le_of_injective (outside i) (outside i).injective
    simp only [Fintype.card_fin] at hz
    omega
  exact ⟨hmP.le,hm,hH,hw,hρ,hp,hN,hNab⟩

/-- The actual ceil and actual sample size also satisfy the paper's
positive-rank and 2ρ≤N gate when the checked endpoints have their
displayed separation. -/
theorem mixed_box_sample_room141 {a a₀ a₁ b E r u ρ N : ℕ}
    {x h M m k QB : ℝ} (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁)
    (hx : 0<x) (hbx : x*(a:ℝ)≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0≤M) (hm0 : 0<m) (hm : m≤M*a) (hk : 0≤k)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hE : (E:ℝ)≤QB*b)
    (hr : r+E=a*b) (hN : N+a+⌈k*(a:ℝ)⌉₊=r+u)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u)
    (hρ : ρ=⌈((a:ℝ)-u-h)*m+k*a⌉₊)
    (hcSize : 2*profileRho139 a₀ a₁ h u M k≤profileN139 a₀ x QB k) :
    0<ρ ∧ 2*ρ≤N := by
  have ha0 : 0<(a₀:ℝ) := Nat.cast_pos.mpr ha₀
  have haR : (a₀:ℝ)≤a := Nat.cast_le.mpr ha
  have ha1R : (a:ℝ)≤a₁ := Nat.cast_le.mpr ha₁
  have hal := ha0.trans_le haR
  have hp : 0<((a:ℝ)-u-h)*m+k*a :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hm0) (mul_nonneg hk hal.le)
  have hρp : 0<ρ := by rw [hρ]; exact Nat.ceil_pos.mpr hp
  have hρup : (ρ:ℝ)≤((a:ℝ)-u-h)*m+k*a+1 := by
    rw [hρ]
    exact (Nat.ceil_lt_add_one hp.le).le
  have hRou := profile_rho_upper139 ha0 haR ha1R hh (Nat.cast_nonneg u) hh0 hM hm hk hρup
  have hNu := profile_N_lower139 ha0 haR hx hbx hQB hQB0 hk hE (profile_roster_lower139 hr hN hk hstyle)
  have h2 : (2:ℝ)*(ρ:ℝ)≤N := by
    calc
      _ ≤ (2*profileRho139 a₀ a₁ h u M k)*(a:ℝ)^2 := by linarith
      _ ≤ profileN139 a₀ x QB k*(a:ℝ)^2 := mul_le_mul_of_nonneg_right hcSize (sq_nonneg _)
      _ ≤ _ := hNu
  exact ⟨hρp,by exact_mod_cast h2⟩

/-- On every row where the total-degree cutoff exceeds the maximum
possible degree, the checked B_n reduces to q^n without enumerating
products. -/
theorem low_choices_card_uncut141 {n q a₀ : ℕ} (h : n*(q-1)<a₀) :
    (lowChoices132 n q a₀).card=q^n := by
  have he : lowChoices132 n q a₀ = Finset.univ := by
    ext j
    have hsum : (∑ i, (j i).val)≤n*(q-1) := by
      calc
        _ ≤ (∑ _ : Fin n, (q-1)) := Finset.sum_le_sum (fun i _ => by have := (j i).isLt; omega)
        _ = _ := by simp
    have hp : (∑ i, (j i).val)<a₀ := hsum.trans_lt h
    simp [lowChoices132,hp]
  rw [he,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

/-- The outside count for the numerical profile is a consequence of
the actual complement of the selected labels. -/
theorem mixed_box_roster_count141 {a r u kS N : ℕ} (k : ℝ)
    (s : Fin kS ↪ Fin r) (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ)
    (hsel : kS+u=a+⌈k*(a:ℝ)⌉₊) :
    N+a+⌈k*(a:ℝ)⌉₊=r+u := by
  have h := Fintype.card_congr (selectedOutsideEquiv134 s out hcover)
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  omega

/-- No normalized estimates need to be invented when the actual contact
ranks are available: all four rate inequalities for a checked row are
expressed as subtraction-free natural cross products. -/
structure MeasuredMixedProfile141 (c : MixedRow134)
    (a b n Q B C H N ρ P : ℕ) : Prop where
  rhoCheck : ρ*c.rho.den≤c.rho.num*a^2
  tCheck : c.T.num*a^2*b*B + c.T.den*n*H*C*min B N + c.T.den*n*N*B≤
    c.T.den*b*B*min B N
  ownerCostCheck : c.cost.den*n*Q*H≤c.cost.num*a^2*b
  movingCostCheck : P*c.right.den≤c.right.num*b*ρ

theorem measured_mixed_pi141 {b n : ℕ} {c : MixedRow134}
    (hc : c ∈ allMixedRows134) (hb : 0<b) (hnb : n≤b)
    (hp : c.pi.num*(2*b)+c.pi.den*(n*(n-1))≤2*b*c.pi.den) :
    c.pi.val≤distinctProbability133 ℝ n b := by
  have hD : 0<(c.pi.den:ℝ) := Nat.cast_pos.mpr (allMixedRows134_sound c hc).2.1.1
  have hB : 0<(2:ℝ)*b := mul_pos (by norm_num) (Nat.cast_pos.mpr hb)
  apply le_trans _ (distinct_probability_union_bound134 hb hnb)
  have he : (1:ℝ) - ((n*(n-1):ℕ):ℝ)/(2*(b:ℝ)) =
      (2*b-((n*(n-1):ℕ):ℝ))/(2*(b:ℝ)) := by
    rw [sub_div,div_self hB.ne']
  rw [NatFrac134.val,he]
  apply (div_le_div_iff₀ hD hB).mpr
  have hh : (c.pi.num:ℝ)*(2*b)+(c.pi.den:ℝ)*((n*(n-1):ℕ):ℝ)≤
      2*b*c.pi.den := by exact_mod_cast hp
  nlinarith only [hh]

theorem measured_mixed_profile_bounds141 {a b n Q B C H N ρ P : ℕ} {c : MixedRow134}
    (hc : c ∈ allMixedRows134) (ha : 0<a) (hb : 0<b) (hB : 0<B) (hρ : 0<ρ)
    (h : MeasuredMixedProfile141 c a b n Q B C H N ρ P) :
    0<sampleTstar133 n b (B:ℝ) (C:ℝ) H N ∧
    (ρ:ℝ)≤c.rho.val*(a:ℝ)^2 ∧
    c.T.val*(a:ℝ)^2≤sampleTstar133 n b (B:ℝ) (C:ℝ) H N ∧
    (((n:ℝ)/(b:ℝ))*(Q:ℝ)*H)≤c.cost.val*(a:ℝ)^2 ∧
    (P:ℝ)/((b:ℝ)*ρ)≤c.right.val := by
  obtain ⟨hrd,_,hTd,hCd,hPd,hRates⟩ := allMixedRows134_sound c hc
  obtain ⟨_,_,_,_,_,hTrounded,_,_,_,_⟩ := real_rates_of_rat134 hRates
  have hb' : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have hB' : 0<(B:ℝ) := Nat.cast_pos.mpr hB
  have hdT : 0<(c.T.den:ℝ) := Nat.cast_pos.mpr hTd.1
  have hMul : 0<(b:ℝ)*(B:ℝ) := mul_pos hb' hB'
  have hE : (c.T.num:ℝ)*(a:ℝ)^2*b*B + (c.T.den:ℝ)*n*H*C*(min B N:ℕ) +
      (c.T.den:ℝ)*n*N*B≤(c.T.den:ℝ)*b*B*(min B N:ℕ) := by exact_mod_cast h.tCheck
  have he' : sampleTstar133 n b (B:ℝ) (C:ℝ) H N =
      (((b:ℝ)*B-(n:ℝ)*H*C)*(min B N:ℕ)-(n:ℝ)*N*B)/((b:ℝ)*B) := by
    rw [Nat.cast_min]
    unfold sampleTstar133 sampleRetention133
    field_simp
  have ht : c.T.val*(a:ℝ)^2≤sampleTstar133 n b (B:ℝ) (C:ℝ) H N := by
    rw [NatFrac134.val,div_mul_eq_mul_div,he']
    apply (div_le_div_iff₀ hdT hMul).mpr
    nlinarith only [hE]
  have hr : (ρ:ℝ)≤c.rho.val*(a:ℝ)^2 := by
    rw [NatFrac134.val,div_mul_eq_mul_div]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hrd.1)).mpr
    exact_mod_cast h.rhoCheck
  have hcost : (((n:ℝ)/(b:ℝ))*(Q:ℝ)*H)≤c.cost.val*(a:ℝ)^2 := by
    rw [NatFrac134.val,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hb' (Nat.cast_pos.mpr hCd.1)).mpr
    have he : (c.cost.den:ℝ)*n*Q*H≤(c.cost.num:ℝ)*(a:ℝ)^2*b := by
      exact_mod_cast h.ownerCostCheck
    nlinarith only [he]
  have hp : (P:ℝ)/((b:ℝ)*ρ)≤c.right.val := by
    rw [NatFrac134.val]
    apply (div_le_div_iff₀ (mul_pos hb' (Nat.cast_pos.mpr hρ))
      (Nat.cast_pos.mpr hPd.1)).mpr
    have he : (P:ℝ)*c.right.den≤(c.right.num:ℝ)*b*ρ := by exact_mod_cast h.movingCostCheck
    nlinarith only [he]
  have hTP : 0<c.T.val := hTrounded.trans_le (roundLow_sound134 hTd)
  exact ⟨(mul_pos hTP (sq_pos_of_pos (Nat.cast_pos.mpr ha))).trans_le ht,hr,ht,hcost,hp⟩

/-- Literal catalogue contradiction in terms of actual integer H,N,ρ and
any integral upper cost P (including the raw sum of the selected flag
widths). No scalar h/M proxy is part of this interface. -/
theorem no_owner_measured_mixed_catalog141
    {I : Type*} [Finite I] {a a₀ b r n E q₀ Q : ℕ} {c : MixedRow134}
    (ha₀ : 0<a₀) (ha : a₀≤a) (hb : 0<b) (hnb : n+1≤b) (hq₀ : 0<q₀)
    (hr : r+E=a*b) (hql : q₀*b≤E) (hQ : E≤b*Q)
    (hc : c ∈ allMixedRows134) (hn : c.n=n+1)
    (hqPi : c.pi.num*(2*b)+c.pi.den*((n+1)*n)≤2*b*c.pi.den)
    (H N ρ P : I → ℕ) (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hMeasured : ∀ i, 0<ρ i → ρ i≤N i →
      MeasuredMixedProfile141 c a b (n+1) Q (lowChoices132 (n+1) q₀ a₀).card
        (lowChoices132 n q₀ a₀).card (H i) (N i) (ρ i) (P i)) :
    ¬ Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r+H i) (ρ i) (P i:ℝ)
        (fun t j l => z (t,Sum.inr j)*z (t,Sum.inl l))
        (fun j l => z (outside i j,Sum.inl l))) := by
  have ha' := ha₀.trans_le ha
  have hπ := measured_mixed_pi141 hc hb hnb (by simpa using hqPi)
  obtain ⟨roster,e,hm,hCap⟩ := balanced_owner_roster141 hb hr hql hQ
  have hprofile (i : I) (hi : 0<ρ i) (hin : ρ i≤N i) :=
    measured_mixed_profile_bounds141 hc ha' hb (low_choices_pos133 ha₀ hq₀) hi
      (hMeasured i hi hin)
  exact no_owner_catalog_incidence136 hb hnb roster e hm ha le_rfl hq₀ ha₀ hCap
    H N ρ (fun i => (P i:ℝ)) outside (fun i hi hin => (hprofile i hi hin).1)
    c hc hn ((a:ℝ)^2) (sq_pos_of_pos (Nat.cast_pos.mpr ha')) hπ
    (fun i hi hin => (hprofile i hi hin).2)

#print axioms measured_mixed_profile_bounds141
#print axioms no_owner_measured_mixed_catalog141

#print axioms low_choices_card_uncut141
#print axioms mixed_box_roster_count141

#print axioms no_actual_integral_mixed_box141
#print axioms mixed_box_sample_room141

#print axioms balanced_owner_roster141
#print axioms rectangular_box_owner_bounds141
end
end RectangularH3.FortyEight
