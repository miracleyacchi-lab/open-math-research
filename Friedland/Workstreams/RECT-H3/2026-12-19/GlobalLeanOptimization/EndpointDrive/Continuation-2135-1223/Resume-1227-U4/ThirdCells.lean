import U4ThirdReplaySelectedCanonicalDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Third
set_option maxHeartbeats 2500000

theorem costs {a L Q C K k w p x y D : ℚ}
    (ha : 25≤a) (width : a^2≤3*L) (wide : 16*a≤L) (qmin : 5/2≤Q) (qmax : 3*Q≤a)
    (klo : Q+2≤k) (khi : 3*k≤a+8) (kd : K*(Q-1)=Q^2)
    (cc : 2*L-5≤C*L) (ws : 3*w≤4*a) (wx : w=L*x) (py : p=Q*L*y)
    (xp : 0<x) (xl : x<1) (yl : y≤1) (wp : w<p) (dn : 0≤D)
    (raw : 1+Q*C*L^2*(x-y)≤D) (coarse : D+k*(L-w)*(p-w)≤p*(Q*L-p)+k*(k-1)*(p-w)) :
    False := by
  have lp : 0<L := by linarith
  have qpos : 1<Q := by linarith
  have room : 0≤L-w := by linarith
  have kbound : k*(k-1) ≤ (L-w)/2 := by
    have z := mul_le_mul khi (show 3*(k-1)≤a+5 by linarith)
      (show 0≤3*(k-1) by linarith) (show 0≤a+8 by linarith)
    by_cases h : a≤47
    · nlinarith [mul_le_mul_of_nonneg_right h (show 0≤a by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right (show 47≤a by linarith) (show 0≤a by linarith)]
  have xsmall : x≤1/12 := by
    apply le_of_mul_le_mul_left _ lp
    linarith
  by_cases bq : 11≤Q
  · have cx : Q*x≤4/3 := by
      apply le_of_mul_le_mul_right _ lp
      have nonneg : 0≤w := by rw [wx];positivity
      nlinarith only [width, mul_le_mul qmax ws (show 0≤3*w by linarith) (show 0≤a by linarith),
        congrArg (fun z:ℚ=>Q*z) wx]
    have cp : 3/2≤C := by
      apply le_of_mul_le_mul_right _ lp
      linarith
    have mass : (Q+3/2)*(L-w)≤k*(L-w)-k*(k-1) := by
      nlinarith only [kbound,mul_le_mul_of_nonneg_right klo room]
    have cr : D+(Q+3/2)*(L-w)*(p-w)≤p*(Q*L-p) := by
      nlinarith only [coarse,mul_le_mul_of_nonneg_right mass (sub_nonneg.mpr wp.le)]
    rw [py,wx] at cr
    let z := Q*(x-y)
    let gain := (Q-3)/2*x*(1-x)
    have gp : 0<gain := by
      unfold gain
      exact mul_pos (mul_pos (by linarith) xp) (by linarith)
    have eq : (Q+3/2)*(L-L*x)*(Q*L*y-L*x)-Q*L*y*(Q*L-Q*L*y)=
        L^2*(z^2-(3/2+(Q-3/2)*x)*z+gain) := by
      unfold gain z;ring
    by_cases h : 0≤z
    · have g : (Q*x)^2/4 ≤ gain := by
        have step := mul_le_mul (show 4*Q/11 ≤ (Q-3)/2 by linarith)
          (show 11/12 ≤ 1-x by linarith) (by norm_num) (show 0≤(Q-3)/2 by linarith)
        unfold gain
        nlinarith only [mul_le_mul_of_nonneg_right step xp.le,
          mul_le_mul_of_nonneg_right cx (show 0≤Q*x by positivity)]
      have pos : 0 ≤ z^2-(3/2+(Q-3/2)*x)*z+gain+C*z := by
        nlinarith only [g,sq_nonneg (z-Q*x/2),
          mul_nonneg (show 0≤C-3/2+3/2*x by linarith) h]
      have dd : 1+C*L^2*z≤D := by unfold z;nlinarith only [raw]
      nlinarith only [cr,eq,dd,mul_nonneg (sq_nonneg L) pos]
    · have pos : 0 < z^2-(3/2+(Q-3/2)*x)*z+gain := by
        have h' : 0<3/2+(Q-3/2)*x := by nlinarith
        nlinarith only [sq_nonneg z,gp,mul_neg_of_pos_of_neg h' (lt_of_not_ge h)]
      nlinarith only [cr,eq,dn,mul_pos (pow_pos lp 2) pos]
  apply wide812_both_signs_shared_50_impossible1141 lp qpos kd wx py xp xl yl wp dn _ _ raw coarse
  · by_cases big : 4≤Q
    · have slack : 2/3≤k-K := by
        apply le_of_mul_le_mul_right _ (show 0<Q-1 by linarith)
        nlinarith only [kd,big,mul_le_mul_of_nonneg_right klo (show 0≤Q-1 by linarith)]
      nlinarith only [kbound,room,mul_le_mul_of_nonneg_right slack room]
    · have slack : 1/3≤k-K := by
        apply le_of_mul_le_mul_right _ (show 0<Q-1 by linarith)
        nlinarith only [kd,qmin,mul_le_mul_of_nonneg_right klo (show 0≤Q-1 by linarith)]
      have n := mul_le_mul_of_nonneg_right slack room
      by_cases tiny : k≤8
      · nlinarith [mul_le_mul tiny tiny (show 0≤k by linarith) (by norm_num)]
      · have huge : 1≤k-K := by
          apply le_of_mul_le_mul_right _ (show 0<Q-1 by linarith)
          nlinarith [mul_nonneg (show 0≤k-8 by linarith) (show 0≤Q-1 by linarith)]
        nlinarith only [kbound,room,mul_le_mul_of_nonneg_right huge room]
  · have xcap : Q*x ≤ 11/12 := by nlinarith
    have paid : -(Q-2)/15 ≤ (C-2)*(Q-1) := by
      apply le_of_mul_le_mul_right _ lp
      nlinarith only [mul_le_mul_of_nonneg_right cc (show 0≤Q-1 by linarith),qmin,
        mul_le_mul_of_nonneg_right (show 225≤L by linarith) (show 0≤Q-2 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1/12≤1-Q*x by linarith) (show 0≤Q-2 by linarith)]

theorem sizes {a b c E l : ℕ} (ha : 25≤a) (quad:threshold (a^2)≤b) (len:l+2=a+b)
    (gt:3*b<E) (upper:2*l≤c+5) :
    let Q := (E:ℚ)/l
    let j := ⌈Q+5/((l:ℚ)-5)⌉₊
    3*j≤a+2 →
      let k := (j:ℚ)+2
      (E:ℚ)<k*(l-k+1) ∧ (E:ℚ)^2≤k*l*(E-l) ∧ (l:ℚ)^2≤((k-1)*l-E)*(c-l) := by
  intro Q j jb k
  have sq : a^2≤3*b := by unfold threshold at quad;omega
  have grow : 25*a≤3*b := (Nat.mul_le_mul_right a ha).trans (by simpa [pow_two] using sq)
  have hl : (5:ℚ)<l := by exact_mod_cast (show 5<l by omega)
  have hp : (0:ℚ)<l := by linarith
  have hq : 2≤Q := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast (show 2*l≤E by omega)
  refine wide812_real_three_size_bounds1135 hl hq (div_mul_cancel₀ _ hp.ne')
    (by have e : 2*(l:ℚ)≤c+5 := by exact_mod_cast upper
        linarith) rfl (Nat.le_ceil _) ?_
  have kl : 2*k≤(a:ℚ) := by unfold k;exact_mod_cast (show 2*(j+2)≤a by omega)
  have al : (a:ℚ)^2≤3*l := by exact_mod_cast (show a^2≤3*l by omega)
  have kp : 0<k := by unfold k;positivity
  nlinarith [mul_le_mul kl kl (show 0≤2*k by positivity) (show (0:ℚ)≤a by positivity)]

end RectangularH3.V24Third
