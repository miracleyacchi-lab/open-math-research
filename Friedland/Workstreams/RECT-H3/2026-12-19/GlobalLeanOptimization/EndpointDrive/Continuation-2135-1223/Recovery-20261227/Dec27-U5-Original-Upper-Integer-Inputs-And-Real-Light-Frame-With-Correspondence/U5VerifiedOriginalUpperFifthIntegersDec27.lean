import U5VerifiedOriginalUpperPeakCoreDec27
import ActualScalar661HighFiveSixLowerThirdNineSharp51AndLiveFA22ExactSplitDec26
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V28Fifth

set_option maxHeartbeats 2500000

def threshold (x : ℕ) := max (max 244 ((x+8)/3-Nat.sqrt x)) (max (14*Nat.sqrt x+2) (if 625≤x then 676 else 244))

theorem bound {a b : ℕ} (h : threshold (a^2)≤b) :
    a^2≤3*(a+b-2) ∧ 14*a+2≤b := by
  unfold threshold at h
  rw [Nat.pow_two,Nat.sqrt_eq] at h
  rw [Nat.pow_two]
  omega

theorem activeCost {a b j q : ℕ} (ha : 20≤a) (hj : 3≤j) (ja : 3*j≤a+2)
    (hw : threshold (a^2) ≤ b) (l : j≤q) (u : q≤j+1) :
    let k := j+2
    let d := j+1
    let v := a-2*j-2
    1 ≤ q ∧ 1 ≤ k-1 ∧ v≤a-k ∧ 1+v≤a-d ∧ 1+v+1+(k-q)*(d-1)≤a ∧
    (k-1)^2≤b-1 ∧ (k-1)*d*(a-k)≤(b-1)*v := by
  by_cases big : 25≤a
  · apply V24Peak.activeCost big hj ja _ l u
    have h : 625 ≤ a^2 := by nlinarith
    unfold threshold at hw
    rw [if_pos h] at hw
    unfold V24Peak.threshold
    omega
  intro k d v
  have cap : 244≤b := by unfold threshold at hw;omega
  have e := Nat.mul_le_mul (show j+1≤9 by omega) (show j+1≤9 by omega)
  have p : (j+1)*(j+1)*(a-k)≤(b-1)*v := by
    apply le_trans _ (Nat.mul_le_mul_right v (show 243≤b-1 by omega))
    unfold v k
    rcases (show j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega) with h|h|h|h|h|h <;> subst j <;> omega
  have g := Nat.mul_le_mul_right (d-1) (show k-q≤2 by unfold k;omega)
  rw [show k-1=j+1 by unfold k;omega,Nat.pow_two]
  unfold d k v at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,p⟩

theorem labels {a b : ℕ} (Q : ℚ) (ha : 20≤a) (hw : threshold (a^2)≤b)
    (lo : 3*(b:ℚ)<Q*(a+(b:ℚ)-2)) (up : Q*(3*(a+(b:ℚ)-2)-5)≤a*(b:ℚ)) :
    let LL := (a:ℚ)+b-2
    let j := ⌈Q+5/(LL-5)⌉₊
    let d := ⌈(Q*LL+j+2)/b⌉₊
    3≤j ∧ 3*j≤a+2 ∧ (d=j ∨ d=j+1) := by
  intro LL j d
  obtain ⟨h,w⟩ := bound hw
  have h1 : (20:ℚ)≤a := by exact_mod_cast ha
  have h2 : (a:ℚ)^2≤3*LL := by
    unfold LL
    zify [show 2≤a+b by omega] at h
    exact_mod_cast h
  have h3 : 14*(a:ℚ)+2≤b := by exact_mod_cast w
  have lp : 0<LL-5 := by unfold LL;linarith
  have bp : 0<(b:ℚ) := by linarith
  have ql : 2<Q := by
    by_contra! g
    nlinarith [mul_le_mul_of_nonneg_right g (show 0≤(a:ℚ)+b-2 by linarith)]
  have qu : 3*(Q+5/(LL-5))≤a := by
    have lim : 3*Q≤a := by
      apply le_of_mul_le_mul_right _ bp
      nlinarith
    have hs : 15≤((a:ℚ)-3*Q)*(LL-5) := by
      unfold LL;nlinarith [mul_nonneg (show 0≤(a:ℚ)-3*Q by linarith) (show 0≤(a:ℚ)-7 by linarith)]
    have := (div_le_iff₀ lp).mpr hs
    rw [show (15:ℚ)=3*5 by norm_num,mul_div_assoc] at this
    linarith
  have ji : Q+5/(LL-5) ≤ (j:ℚ) := Nat.le_ceil _
  have jj : (j:ℚ) < Q+5/(LL-5)+1 :=
    Nat.ceil_lt_add_one (by have := div_nonneg (by norm_num : 0≤(5:ℚ)) lp.le;linarith)
  have jq : Q≤(j:ℚ) := by have := div_nonneg (by norm_num : 0≤(5:ℚ)) lp.le;linarith
  have jl : 2<j := by exact_mod_cast (show (2:ℚ)<j by linarith)
  have ju : 3*j<a+3 := by exact_mod_cast (show 3*(j:ℚ)<a+3 by linarith)
  have du : d≤j+1 := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ bp]
    push_cast
    have js := mul_le_mul_of_nonneg_right jq bp.le
    have e : 5/(LL-5) ≤ 1 := (div_le_iff₀ lp).mpr (by unfold LL;linarith)
    have jj' : (j:ℚ) ≤ Q+2 := by linarith
    have qa : Q*(a:ℚ) ≤ b+2 := by
      have z := mul_le_mul_of_nonneg_left h2 (show 0≤Q by linarith)
      apply le_of_mul_le_mul_right _ (show 0<(a:ℚ) by linarith)
      have v : 3*Q≤a := by
        apply le_of_mul_le_mul_right _ bp
        nlinarith
      unfold LL at z
      nlinarith only [z,up,v,h1]
    unfold LL
    by_cases large : 6≤Q
    · nlinarith only [qa,js,jj',large]
    · nlinarith only [js,jj',h3,h1,ql,large,mul_le_mul_of_nonneg_right (show Q≤6 by linarith) (show 0≤(a:ℚ) by linarith)]
  have dl : j-1<d := by
    apply Nat.lt_ceil.mpr
    rw [lt_div_iff₀ bp,Nat.cast_sub (by omega)]
    push_cast
    have z : 5/(LL-5)*(b:ℚ)≤5 := by
      apply le_trans (mul_le_mul_of_nonneg_left (show (b:ℚ)≤LL-5 by unfold LL;linarith)
        (show 0≤5/(LL-5) by positivity))
      rw [div_mul_cancel₀ _ lp.ne']
    have jx := mul_lt_mul_of_pos_right jj bp
    have extra : 5 ≤ Q*(LL-b) := by unfold LL;nlinarith
    linarith
  omega

theorem ceilInput {a b c : ℕ} (ha : 20≤a) (_ab:a≤b) (cap:2*L a b≤c+5) :
    (3*L a b-5)*deficit a b c≤a*b*L a b :=
  (Nat.mul_le_mul_right _ (show 3*L a b-5≤L a b+c by omega)).trans
    (wide812_original_ceil_deficit_product1103 (by omega) (by unfold L at *;omega))

theorem roster {a b E L j active : ℕ} (ha : 20≤a) (hj : 3≤j) (ja : 3*j≤a+2)
    (len:L+2=a+b) (hx:((j:ℤ)-1)*L≤E+5) (hy:E+j+2≤b*(j-1)+active+1) :
    (j+1)^2≤active ∧ j*(j+1)*(a-j-2)≤active*(a-2*j) := by
  by_cases big : 25≤a
  · exact wide812_active_count_to_both_physical_budgets1109 big hj ja len hx hy
  have hx' : (j-1)*L≤E+5 := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega)] at hx
    exact_mod_cast hx
  rw [Nat.mul_comm b] at hy
  rcases (show j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega) with h|h|h|h|h|h
  · subst j
    have bot : 35 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
  · subst j
    have bot : 54 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
  · subst j
    have bot : 73 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
  · subst j
    have bot : 92 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
  · subst j
    have bot : 111 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
  · subst j
    have bot : 144 ≤ active := by omega
    refine ⟨by norm_num;omega,le_trans ?_ (Nat.mul_le_mul_right _ bot)⟩
    omega
end RectangularH3.V28Fifth
