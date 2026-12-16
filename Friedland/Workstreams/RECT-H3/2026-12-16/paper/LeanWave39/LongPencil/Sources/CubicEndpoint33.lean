import QuotaRoute32
import FortyEightProbability
import FortyEightSplitExit
import Mathlib.Tactic.NormNum

/-!
A closed mixed-exit inequality at degree three. All endpoint comparisons
are exact, including the powers and the distinct-tuple probability.
-/
namespace RectangularH3.FortyEight
noncomputable section

theorem full_box33 {a n q : ℕ} (hn : 0 < n) (hq : 0 < q) (ha : n*q ≤ a) :
    B n q a = q^n := by
  have he : words n q a = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro s
    apply mem_words.mpr
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show (s i).val ≤ q-1 from Nat.le_sub_one_of_lt (s i).isLt)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact (h.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq (by decide)) hn)).trans_le ha
  unfold B
  rw [he,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem cubic_endpoint33 {p T A ρ U : ℝ}
    (hp : 9/10 ≤ p) (hT : 2/3 ≤ T) (hA : A ≤ 1/512)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/512) (hU : U ≤ 6) :
    MixedTest 3 p T A ρ U := by
  refine ⟨by decide,hr,1/8,9/10,2/3,1/512,1/512,6,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩ <;>
    norm_num

theorem cubic_probability33 {b : ℕ} (hb : 30 ≤ b) :
    9/10 ≤ distinctProb 3 b := by
  have hb' : (30 : ℝ) ≤ b := by exact_mod_cast hb
  apply le_trans _ (distinctProb_lower (by omega : 0 < b) 3)
  have h₀ : 0 < (b : ℝ) := by linarith
  norm_num
  field_simp
  linarith

theorem cubic_gain33 {a b q H N : ℝ} (ha : 512 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (hm : 96*H ≤ b*q) (hq' : a*a ≤ q^3)
    (hN : 7*(a*a) ≤ 10*N) (hN' : N ≤ a*b) :
    2/3 ≤ ((1 - (q^2 / q^3)*3*(H/b)) * min (q^3) N - 3*(N/b)) / (a*a) := by
  have h₀ : 0 < a := by linarith
  have h₁ : q^2 / q^3 = 1/q := by field_simp
  have h₂ : 1/q*3*(H/b) ≤ 1/32 := by
    field_simp
    linarith only [hm]
  have h₃ : (7/10)*(a*a) ≤ min (q^3) N :=
    le_min (by linarith only [hq',sq_nonneg a]) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos h₀ h₀)]
  have h₅ := mul_le_mul (show (31:ℝ)/32 ≤ 1-1/q*3*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₀,h₅,h₄,mul_le_mul_of_nonneg_right ha h₀.le]

theorem cubic_cost33 {a b H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 1536*H ≤ b*a) : a*3*(H/b)/(a*a) ≤ 1/512 := by
  field_simp
  linarith only [hh]

theorem cubic_test33 {a b q H N ρ W : ℕ} (ha : 512 ≤ a) (hb : a ≤ b)
    (hq : 0 < q) (hq' : a*a ≤ q^3) (hq'' : 3*q ≤ a)
    (hm : 96*H ≤ b*q) (hh : 1536*H ≤ b*a)
    (hN : 7*(a*a) ≤ 10*N) (hN' : N ≤ a*b)
    (hr : 0 < ρ) (hr' : 512*ρ ≤ a*a) (hW : W ≤ 6*(b*ρ)) :
    PointTest 2 b q a H N ρ ((a:ℝ)*a) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply cubic_endpoint33 (cubic_probability33 (by omega : 30 ≤ b))
  · unfold gain
    rw [full_box33 (n:=2) (by decide) hq (by omega),
      full_box33 (n:=3) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact cubic_gain33 (by exact_mod_cast ha) hb' (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact cubic_cost33 ha' hb' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' ha')
  · have h : (512:ℝ)*ρ ≤ (a:ℝ)*a := by exact_mod_cast hr'
    apply (div_le_iff₀ (mul_pos ha' ha')).mpr
    linarith only [h]
  · exact (div_le_iff₀ (mul_pos hb' hr₀)).mpr (by exact_mod_cast hW)

#print axioms full_box33
#print axioms cubic_endpoint33
#print axioms cubic_probability33
#print axioms cubic_gain33
#print axioms cubic_cost33
#print axioms cubic_test33
end
end RectangularH3.FortyEight

/-! Uniform integer data for the cubic point test. These are bounds on
    ranks of a genuine single polynomial word, not on the pooled ranks
    of a whole kernel or on a nominal contact plane. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ : ℕ}

def CubicWindow33 (a b c q : ℕ) : Prop :=
  3*L a b ≤ c ∧ 0 < q ∧ 3*q ≤ a ∧ q ≤ deficit a b c / b ∧ a*a ≤ q^3

theorem cubic_axis33 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (h : WordWindow31 a b c H M) : 3*H ≤ b*M ∧ 2*H ≤ a*M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hL : 3*a ≤ 2*L a b ∧ b ≤ L a b := by unfold L;omega
  have h₀ := h.2.2.2.2.2
  have h₁ := Nat.mul_le_mul_left H (show 2*L a b+(L a b-M) ≤ c by omega)
  rw [Nat.mul_add,Nat.mul_comm H c] at h₁
  have h₂ : H*(2*L a b) < a*b*M :=
    (show H*(2*L a b) < expected a b c*M by omega).trans_le
      (Nat.mul_le_mul_right M (expected_pos_lt_product hs).2.le)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    calc
      3*H*a = H*(3*a) := by ring
      _ ≤ H*(2*L a b) := Nat.mul_le_mul_left _ hL.1
      _ ≤ a*b*M := h₂.le
      _ = b*M*a := by ring
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < b by omega)
    calc
      2*H*b = H*(2*b) := by ring
      _ ≤ H*(2*L a b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL.2)
      _ ≤ a*b*M := h₂.le
      _ = a*M*b := by ring

theorem cubic_old33 (hs : Strict a b c) (ha : 512 ≤ a) (hc : 3*L a b ≤ c) :
    7*(a*a) ≤ 10*(expected a b c-selected32 a b) ∧
    expected a b c-selected32 a b ≤ a*b := by
  have hb := hs.ordered₁
  have he := deficit_scale32 (q:=4) hs (by omega)
  have hr := (expected_pos_lt_product hs).2.le
  have hp : selected32 a b ≤ a := min_le_left _ _
  have hh := Nat.mul_le_mul_left a hb
  have h := Nat.mul_le_mul_left a (show 20 ≤ b by omega)
  rw [Nat.mul_comm a 20] at h
  unfold deficit at he
  omega

theorem cubic_owners33 (hs : Strict a b c) (hw : CubicWindow33 a b c q)
    (h : WordWindow31 a b c H M) (hM : 512*M ≤ a) (hM' : 32*M ≤ q) :
    96*H ≤ b*q ∧ 1536*H ≤ b*a ∧
    512*excess32 a b H M ≤ a*a ∧
    (H+excess32 a b H M)*(L a b-M) ≤ 6*(b*excess32 a b H M) := by
  have hb := hs.ordered₁
  obtain ⟨h₁,h₂⟩ := cubic_axis33 hs hw.1 h
  obtain ⟨hp,_,_,_,he⟩ := word_route32 hs (Or.inl hw.1) h
  have hd : depth32 a b M = M := by
    unfold depth32 selected32
    have := hs.first
    omega
  rw [hd] at he
  have h₃ : 3*H ≤ 2*(selected32 a b*M) := by
    unfold selected32
    rcases le_total a ((b+1)/2) with hle|hle
    · rw [min_eq_left hle]
      omega
    · rw [min_eq_right hle,← Nat.mul_assoc]
      exact h₁.trans (Nat.mul_le_mul_right M (by omega))
  have h₄ := Nat.mul_le_mul_left b hM
  have h₅ := Nat.mul_le_mul_left b hM'
  have h₆ := Nat.mul_le_mul_left a hM
  have h₇ := Nat.mul_le_mul_right M hp
  rw [Nat.mul_left_comm b 512] at h₄
  rw [Nat.mul_left_comm b 32] at h₅
  rw [Nat.mul_left_comm a 512] at h₆
  refine ⟨by omega,by omega,by omega,?_⟩
  let ρ := excess32 a b H M
  calc
    (H+ρ)*(L a b-M) ≤ (3*ρ)*(2*b) := Nat.mul_le_mul (by unfold ρ;omega) (by unfold L;omega)
    _ = 6*(b*ρ) := by ring

theorem lower_letters33 (hs : Strict a b c) (h : q*b*(L a b+c) ≤ a*b*L a b) :
    q ≤ deficit a b c / b := by
  have ha := hs.first
  have hb := hs.ordered₁
  let r := expected a b c
  let d := L a b+c
  have hr : 0 < r := (expected_pos_lt_product hs).1
  have hd : 0 < d := by unfold d L;omega
  have he : a*b*c > d*(r-1) := by
    by_contra! he
    apply Nat.not_le.mpr (show r-1 < r by omega)
    change expected a b c ≤ r-1
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mpr
    rwa [show a+b+c-2 = d by unfold d L;omega]
  change q*b*d ≤ _ at h
  have ht : (q*b+(r-1))*d < a*b*d := by
    rw [Nat.add_mul,Nat.mul_comm (r-1) d,show a*b*d = a*b*L a b+a*b*c from Nat.mul_add _ _ _]
    omega
  have hlt := Nat.lt_of_mul_lt_mul_right ht
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
  change q*b ≤ a*b-r
  omega

theorem cubic_band33 (hs : Strict a b c) (ha : 1000 ≤ a)
    (hl : 3*L a b ≤ c) (hu : c ≤ 8*L a b) : CubicWindow33 a b c (a/9) := by
  let q := a/9
  have hq : 9*q ≤ a ∧ a ≤ 10*q ∧ 100 ≤ q := by unfold q;omega
  change CubicWindow33 a b c q
  refine ⟨hl,by omega,by omega,lower_letters33 hs ?_,?_⟩
  · calc
      q*b*(L a b+c) ≤ q*b*(9*L a b) := Nat.mul_le_mul_left _ (by omega)
      _ = (9*q)*b*L a b := by ring
      _ ≤ a*b*L a b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq.1)
  · calc
      a*a ≤ 10*q*(10*q) := Nat.mul_le_mul hq.2.1 hq.2.1
      _ = 100*(q*q) := by ring
      _ ≤ q*(q*q) := Nat.mul_le_mul_right _ hq.2.2
      _ = q^3 := by ring

#print axioms cubic_axis33
#print axioms cubic_old33
#print axioms cubic_owners33
#print axioms lower_letters33
#print axioms cubic_band33
end
end RectangularH3.FortyEight
