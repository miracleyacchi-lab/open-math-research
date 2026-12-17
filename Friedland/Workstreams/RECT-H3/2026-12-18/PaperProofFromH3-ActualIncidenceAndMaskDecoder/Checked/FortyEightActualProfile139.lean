import FortyEightMixedCatalog136
import FortyEightEndpoints134
import FortyEightDistinct134

/-! Exact conversion of the actual full-plane or mixed contact profile to
the normalized endpoints in FORTYEIGHT §4. No geometrical genericity or
catalog coverage is assumed or asserted by the arithmetic lemmas. -/
namespace RectangularH3.FortyEight
noncomputable section

def profileRho139 (a₀ a₁ h u M k : ℝ) : ℝ :=
  (1-(h+u)/a₁)*M+k/a₀+1/a₀^2

def profileN139 (a₀ x QB k : ℝ) : ℝ :=
  (1-QB/a₀)*x-(1+k)/a₀

def profileH139 (h M x : ℝ) : ℝ := h*M/x

def profileRight139 (a₀ x h u M k : ℝ) : ℝ :=
  (1+1/x)*(1+h*M/((a₀-u-h)*M+k))

theorem profile_rho_upper139 {a₀ a a₁ h u M m k ρ : ℝ}
    (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁)
    (hh : 0≤h) (hu : 0≤u) (hh0 : h+u<a₀)
    (hM : 0≤M) (hm : m≤M*a) (hk : 0≤k)
    (hr : ρ≤(a-u-h)*m+k*a+1) :
    ρ≤profileRho139 a₀ a₁ h u M k*a^2 := by
  have ha' := ha₀.trans_le ha
  have ha₁' := ha'.trans_le ha₁
  have hs : 0≤h+u := add_nonneg hh hu
  have hcoef : a-u-h ≤ (1-(h+u)/a₁)*a := by
    have h : (h+u)*a/a₁ ≤ h+u := (div_le_iff₀ ha₁').mpr <|
      mul_le_mul_of_nonneg_left ha₁ hs
    rw [mul_div_right_comm] at h
    linarith
  have hk' : k≤(k/a₀)*a := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha₀).mpr
    exact mul_le_mul_of_nonneg_left ha hk
  have ho : 1≤(1/a₀^2)*a^2 := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (sq_pos_of_pos ha₀)).mpr (by simpa using pow_le_pow_left₀ ha₀.le ha 2)
  calc
    ρ≤(a-u-h)*m+k*a+1 := hr
    _ ≤ ((1-(h+u)/a₁)*a)*(M*a)+((k/a₀)*a)*a+(1/a₀^2)*a^2 := by
      exact add_le_add
        (add_le_add ((mul_le_mul_of_nonneg_left hm (by linarith)).trans
          (mul_le_mul_of_nonneg_right hcoef (mul_nonneg hM ha'.le)))
          (mul_le_mul_of_nonneg_right hk' ha'.le)) ho
    _ = _ := by unfold profileRho139; ring

theorem profile_N_lower139 {a₀ a b x QB k E N : ℝ}
    (ha₀ : 0<a₀) (ha : a₀≤a)
    (hx : 0<x) (hb : x*a≤b)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hk : 0≤k)
    (hE : E≤QB*b) (hN : a*b-E-a-k*a≤N) :
    profileN139 a₀ x QB k*a^2≤N := by
  have ha' := ha₀.trans_le ha
  have hq' : 0≤1-QB/a₀ := sub_nonneg.mpr <| (div_le_one ha₀).mpr hQB0
  have hcoef : (1-QB/a₀)*a≤a-QB := by
    have hu : QB≤QB/a₀*a := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ ha₀).mpr (mul_le_mul_of_nonneg_left ha hQB)
    linarith
  have hN' : (a-QB)*b-(1+k)*a≤N := by linarith
  have hp : ((1-QB/a₀)*a)*(x*a)≤(a-QB)*b :=
    (mul_le_mul_of_nonneg_left hb (mul_nonneg hq' ha'.le)).trans
      (mul_le_mul_of_nonneg_right hcoef ((mul_pos hx ha').le.trans hb))
  have hm : (1+k)*a≤((1+k)/a₀*a)*a := by
    apply mul_le_mul_of_nonneg_right _ ha'.le
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha₀).mpr (mul_le_mul_of_nonneg_left ha (by linarith))
  calc
    profileN139 a₀ x QB k*a^2 = ((1-QB/a₀)*a)*(x*a)-((1+k)/a₀*a)*a := by
      unfold profileN139; ring
    _ ≤ (a-QB)*b-(1+k)*a := sub_le_sub hp hm
    _ ≤ N := hN'

theorem profile_H_upper139 {a b x h M m H : ℝ}
    (ha : 0<a) (hx : 0<x) (hb : x*a≤b)
    (hh : 0≤h) (hM : 0≤M) (hm : m≤M*a) (hH : H≤h*m) :
    H/b≤profileH139 h M x := by
  have hb' := (mul_pos hx ha).trans_le hb
  have hhM : 0≤h*M := mul_nonneg hh hM
  calc
    H/b ≤ (h*(M*a))/b := div_le_div_of_nonneg_right
      (hH.trans (mul_le_mul_of_nonneg_left hm hh)) hb'.le
    _ ≤ (h*(M*a))/(x*a) := div_le_div_of_nonneg_left
      (mul_nonneg hh (mul_nonneg hM ha.le)) (mul_pos hx ha) hb
    _ = _ := by unfold profileH139; field_simp

theorem profile_right_upper139 {a₀ a b x h u M m k H w ρ P : ℝ}
    (ha₀ : 0<a₀) (ha : a₀≤a) (hx : 0<x) (hb : x*a≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hm0 : 0≤m) (hm : m≤M*a)
    (hk : 0≤k) (hH0 : 0≤H) (hH : H≤h*m) (hw : w≤a+b)
    (hr0 : 0<ρ) (hr : (a-u-h)*m+k*a≤ρ) (hP : P≤(H+ρ)*w) :
    P/(b*ρ)≤profileRight139 a₀ x h u M k := by
  let d := (a₀-u-h)*M+k
  have ha' := ha₀.trans_le ha
  have hb' := (mul_pos hx ha').trans_le hb
  have hd : 0<d := by dsimp [d]; exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hM) hk
  have hsmall : d*m≤M*ρ := by
    have hs : (a₀-u-h)*m≤(a-u-h)*m := mul_le_mul_of_nonneg_right (by linarith) hm0
    calc
      d*m = M*((a₀-u-h)*m)+k*m := by unfold d; ring
      _ ≤ M*((a-u-h)*m)+k*(M*a) := add_le_add
        (mul_le_mul_of_nonneg_left hs hM.le) (mul_le_mul_of_nonneg_left hm hk)
      _ = M*((a-u-h)*m+k*a) := by ring
      _ ≤ M*ρ := mul_le_mul_of_nonneg_left hr hM.le
  have hfrac : H/ρ≤h*M/d := by
    apply (div_le_div_iff₀ hr0 hd).mpr
    calc
      H*d ≤ (h*m)*d := mul_le_mul_of_nonneg_right hH hd.le
      _ = h*(d*m) := by ring
      _ ≤ h*(M*ρ) := mul_le_mul_of_nonneg_left hsmall hh
      _ = h*M*ρ := by ring
  have hw' : w/b≤1+1/x := by
    have hz : a/b≤1/x := by
      apply (div_le_div_iff₀ hb' hx).mpr
      simpa [mul_comm] using hb
    calc
      w/b ≤ (a+b)/b := div_le_div_of_nonneg_right hw hb'.le
      _ = 1+a/b := by rw [add_div,div_self hb'.ne',add_comm]
      _ ≤ _ := add_le_add_right hz 1
  calc
    P/(b*ρ)≤((H+ρ)*w)/(b*ρ) := div_le_div_of_nonneg_right hP (mul_pos hb' hr0).le
    _ = (1+H/ρ)*(w/b) := by field_simp; ring
    _ ≤ (1+h*M/d)*(1+1/x) := by
      have h0 : 0≤1+H/ρ := by positivity
      have hx' : 0≤1+1/x := by positivity
      exact (mul_le_mul_of_nonneg_left hw' h0).trans <|
        mul_le_mul_of_nonneg_right (add_le_add_right hfrac 1) hx'
    _ = _ := by unfold profileRight139 d; ring

/-- Roster count from §2; the +2 adjustment in the mixed case
pays for the upward rounding of the singleton count. -/
theorem profile_roster_lower139 {a b E r N u : ℕ} {k : ℝ}
    (hcrit : r+E=a*b) (hcount : N+a+⌈k*(a:ℝ)⌉₊=r+u)
    (hk : 0≤k) (hstyle : (u=0 ∧ k=0) ∨ 1≤u) :
    (a:ℝ)*b-E-a-k*a≤N := by
  have ht : (r:ℝ)+E=(a:ℝ)*b := by exact_mod_cast hcrit
  have hs : (N:ℝ)+a+(⌈k*(a:ℝ)⌉₊:ℕ)=(r:ℝ)+u := by exact_mod_cast hcount
  have hce : (⌈k*(a:ℝ)⌉₊:ℕ) ≤ k*a+u := by
    rcases hstyle with ⟨rfl,rfl⟩ | hu
    · simp
    · have hu' : (1:ℝ)≤u := by exact_mod_cast hu
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hk (Nat.cast_nonneg a))
      linarith
  linarith

/-- Exact profile-to-catalog bridge for one mixed leaf. Its inputs are the
geometric bounds on m,H,w and the row's stated endpoint formulas, not
the normalized bounds demanded by no_owner_catalog_incidence136. -/
theorem actual_profile_catalog_inputs139
    {a a₀ a₁ b n q₀ H N ρ Q E r u : ℕ}
    {x h M m k QB w P : ℝ} {c : MixedRow134}
    (hc : c ∈ allMixedRows134)
    (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁)
    (hx : 0<x) (hb : x*(a:ℝ)≤b) (hnb : n≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hm0 : 0≤m) (hm : m≤M*a)
    (hk : 0≤k) (hH : (H:ℝ)≤h*m) (hw : w≤(a:ℝ)+b)
    (hρ0 : 0<ρ) (hρ : ρ=⌈((a:ℝ)-u-h)*m+k*a⌉₊)
    (hP : P≤((H:ℝ)+ρ)*w)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hE : (E:ℝ)≤QB*b)
    (hr : r+E=a*b) (hN : N+a+⌈k*(a:ℝ)⌉₊=r+u)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u) (hNnear : N≤a*b)
    (hq₀ : 0<q₀)
    (hcR : profileRho139 a₀ a₁ h u M k≤c.rho.val)
    (hcN : 0≤profileN139 a₀ x QB k)
    (hcT : c.T.val≤endpointT0134 n a₀ a₁
      ((lowChoices132 n q₀ a₀).card:ℝ)
      ((lowChoices132 (n-1) q₀ a₀).card:ℝ)
      (profileH139 h M x) (profileN139 a₀ x QB k))
    (hcC : endpointCost0134 n a₀ Q (profileH139 h M x)≤c.cost.val)
    (hcU : profileRight139 a₀ x h u M k≤c.right.val)
    (hcPi : c.pi.val≤1-((n*(n-1):ℕ):ℝ)/(2*((a₀:ℝ)*x))) :
    c.pi.val≤distinctProbability133 ℝ n b ∧
    0<sampleTstar133 n b ((lowChoices132 n q₀ a₀).card:ℝ)
      ((lowChoices132 (n-1) q₀ a₀).card:ℝ) H N ∧
    (ρ:ℝ)≤c.rho.val*(a:ℝ)^2 ∧
    c.T.val*(a:ℝ)^2≤sampleTstar133 n b ((lowChoices132 n q₀ a₀).card:ℝ)
      ((lowChoices132 (n-1) q₀ a₀).card:ℝ) H N ∧
    ((n:ℝ)/(b:ℝ))*(Q:ℝ)*H≤c.cost.val*(a:ℝ)^2 ∧
    P/((b:ℝ)*ρ)≤c.right.val := by
  have ha₀' : 0<(a₀:ℝ) := Nat.cast_pos.mpr ha₀
  have ha' : (a₀:ℝ)≤a := Nat.cast_le.mpr ha
  have ha₁' : (a:ℝ)≤a₁ := Nat.cast_le.mpr ha₁
  have haP := ha₀'.trans_le ha'
  have hb' := (mul_pos hx haP).trans_le hb
  have hbN : 0<b := Nat.cast_pos.mp hb'
  have hce : 0≤((a:ℝ)-u-h)*m+k*a :=
    add_nonneg (mul_nonneg (by linarith) hm0) (mul_nonneg hk haP.le)
  have hrlo : ((a:ℝ)-u-h)*m+k*a≤ρ := by rw [hρ]; exact Nat.le_ceil _
  have hrup : (ρ:ℝ)≤((a:ℝ)-u-h)*m+k*a+1 := by
    rw [hρ]
    exact (Nat.ceil_lt_add_one hce).le
  have hHH : (H:ℝ)/b≤profileH139 h M x := profile_H_upper139 haP hx hb hh hM.le hm hH
  have hNN : profileN139 a₀ x QB k*(a:ℝ)^2≤N :=
    profile_N_lower139 ha₀' ha' hx hb hQB hQB0 hk hE (profile_roster_lower139 hr hN hk hstyle)
  rcases allMixedRows134_sound c hc with ⟨_,_,hTround,_,_,hRates⟩
  obtain ⟨_,_,_,_,_,hTrounded,_,_,_,_⟩ := real_rates_of_rat134 hRates
  have hcTP : 0<c.T.val := hTrounded.trans_le (roundLow_sound134 hTround)
  have hT' := endpoints_Tstar_lower134 (n:=n) hbN ha₀' ha' ha₁'
    (Nat.cast_pos.mpr (low_choices_pos133 (n:=n) ha₀ hq₀))
    (Nat.cast_nonneg _) hcN hHH hNN
    (by exact_mod_cast hNnear) (hcTP.trans_le hcT)
  have hT := (mul_le_mul_of_nonneg_right hcT (sq_nonneg (a:ℝ))).trans hT'
  refine ⟨hcPi.trans (distinct_probability_box_lower134 hbN hnb (mul_pos ha₀' hx)
    (by simpa [mul_comm] using (mul_le_mul_of_nonneg_left ha' hx.le).trans hb)),
    (mul_pos hcTP (sq_pos_of_pos haP)).trans_le hT, ?_, hT, ?_, ?_⟩
  · exact (profile_rho_upper139 ha₀' ha' ha₁' hh (Nat.cast_nonneg _) hh0 hM.le hm hk hrup).trans
      (mul_le_mul_of_nonneg_right hcR (sq_nonneg (a:ℝ)))
  · exact (endpoints_cost_upper134 ha₀' ha' (Nat.cast_nonneg Q) le_rfl
      (by positivity) hHH).trans (mul_le_mul_of_nonneg_right hcC (sq_nonneg (a:ℝ)))
  · exact (profile_right_upper139 ha₀' ha' hx hb hh hh0 hM hm0 hm hk
      (Nat.cast_nonneg _) hH hw (Nat.cast_pos.mpr hρ0) hrlo hP).trans hcU

/-- End-to-end arithmetic dispatch for one FORTYEIGHT mixed leaf, from
the actual profile hypotheses to the catalog contradiction. The theorem
does not prove that every defect profile satisfies a catalog leaf. -/
theorem no_owner_actual_profile_catalog139
    {I : Type*} [Finite I] {a a₀ a₁ b r n q q₀ Q E u : ℕ}
    {x h M k QB : ℝ} {c : MixedRow134}
    (hb : 0<b) (hnb : n+1≤b)
    (roster : Fin b → ℕ) (e : Roster136 roster ≃ Fin r)
    (hroster : ∀ j, roster j+q≤a) (hQ : ∀ j, a-roster j≤Q)
    (ha₀ : 0<a₀) (ha : a₀≤a) (ha₁ : a≤a₁) (hq : q₀≤q) (hq₀ : 0<q₀)
    (hx : 0<x) (hbx : x*(a:ℝ)≤b)
    (hh : 0≤h) (hh0 : h+u<a₀) (hM : 0<M) (hk : 0≤k)
    (hQB : 0≤QB) (hQB0 : QB≤a₀) (hE : (E:ℝ)≤QB*b) (hr : r+E=a*b)
    (hstyle : (u=0 ∧ k=0) ∨ 1≤u)
    (hc : c ∈ allMixedRows134) (hn : c.n=n+1)
    (hcR : profileRho139 a₀ a₁ h u M k≤c.rho.val)
    (hcN : 0≤profileN139 a₀ x QB k)
    (hcT : c.T.val≤endpointT0134 (n+1) a₀ a₁
      ((lowChoices132 (n+1) q₀ a₀).card:ℝ)
      ((lowChoices132 n q₀ a₀).card:ℝ)
      (profileH139 h M x) (profileN139 a₀ x QB k))
    (hcC : endpointCost0134 (n+1) a₀ Q (profileH139 h M x)≤c.cost.val)
    (hcU : profileRight139 a₀ x h u M k≤c.right.val)
    (hcPi : c.pi.val≤1-(((n+1)*n:ℕ):ℝ)/(2*((a₀:ℝ)*x)))
    (H N ρ : I → ℕ) (m w budget : I → ℝ) (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hProfile : ∀ i, 0<ρ i → ρ i≤N i →
      0≤m i ∧ m i≤M*a ∧ (H i:ℝ)≤h*m i ∧ w i≤(a:ℝ)+b ∧
      ρ i=⌈((a:ℝ)-u-h)*m i+k*a⌉₊ ∧
      budget i≤((H i:ℝ)+ρ i)*w i ∧ N i+a+⌈k*(a:ℝ)⌉₊=r+u ∧ N i≤a*b) :
    ¬ Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r+H i) (ρ i) (budget i)
        (fun t j l => z (t,Sum.inr j)*z (t,Sum.inl l))
        (fun j l => z (outside i j,Sum.inl l))) := by
  have prof (i : I) (hi : 0<ρ i) (hin : ρ i≤N i) := by
    obtain ⟨hm0,hm,hH,hw,hρ,hP,hN,hNnear⟩ := hProfile i hi hin
    exact actual_profile_catalog_inputs139 hc ha₀ ha ha₁ hx hbx hnb hh hh0 hM hm0 hm
      hk hH hw hi hρ hP hQB hQB0 hE hr hN hstyle hNnear hq₀ hcR hcN
      (by simpa using hcT) hcC hcU (by simpa using hcPi)
  have hpi := hcPi.trans (distinct_probability_box_lower134 hb hnb
    (mul_pos (Nat.cast_pos.mpr ha₀) hx) (by
      simpa [mul_comm] using (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hx.le).trans hbx))
  refine no_owner_catalog_incidence136 hb hnb roster e hroster ha hq hq₀ ha₀ hQ
    H N ρ budget outside ?_ c hc hn ((a:ℝ)^2)
    (sq_pos_of_pos ((Nat.cast_pos.mpr ha₀).trans_le (Nat.cast_le.mpr ha))) ?_ ?_
  · intro i hi hin
    simpa using (prof i hi hin).2.1
  · simpa using hpi
  · intro i hi hin
    simpa using (prof i hi hin).2.2

#print axioms no_owner_actual_profile_catalog139

#print axioms profile_roster_lower139
#print axioms actual_profile_catalog_inputs139

#print axioms profile_rho_upper139
#print axioms profile_N_lower139
#print axioms profile_H_upper139
#print axioms profile_right_upper139
end
end RectangularH3.FortyEight
