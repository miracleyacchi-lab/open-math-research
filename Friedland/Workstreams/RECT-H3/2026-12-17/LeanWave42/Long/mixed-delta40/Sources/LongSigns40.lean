import Mathlib.Tactic.Linarith

/-! Scalar ledger for the complete-offset balanced high layers.
Use of a bound on a *genuine* polar, of a falling-star upper bound,
and of the true motion inequality remains explicit. -/
namespace RectangularH3.FortyEight
variable {a b t c q r E M H w p e v g k : ℕ}

theorem scale_sign40 (hq : 800≤q) (ha : 1000*q≤a) (_ht : 0<t)
    (hb : t≤2*b) (hr : r+E=a*b) (he : E<(q+1)*t) (hc : r*t<E*c+t+c) :
    20*t≤c := by
  have h₁ : a*b < (q+1)*(t+c) := by
    suffices h : a*b*t < (q+1)*(t+c)*t from Nat.lt_of_mul_lt_mul_right h
    have h₀ := Nat.mul_le_mul_right (t+c) (show E+1≤(q+1)*t by omega)
    rw [← hr]
    linarith only [hc,h₀]
  by_contra! hn
  have h₂ := Nat.mul_le_mul_left (q+1) (show t+c≤42*b by omega)
  linarith only [h₁,h₂,Nat.mul_le_mul_right b (show 42*(q+1)≤a by omega)]

theorem height_sign40 (hq : 800≤q) (hc : 20*t≤c)
    (hr : r≤c*(q+1)) (hw : w≤t) (h : c*H<H*w+r*M) :
    10*H≤11*q*M := by
  suffices hx : 10*H*c<11*q*M*c from (Nat.lt_of_mul_lt_mul_right hx).le
  have h₁ := Nat.mul_le_mul_left H (show 20*w≤c by omega)
  have h₂ := Nat.mul_le_mul_right M hr
  have h₃ := Nat.mul_le_mul_right (M*c) hq
  linarith only [h,h₁,h₂,h₃,Nat.zero_le (M*c)]

theorem width_sign40 (hq : 800≤q) (hab : a≤b) (he : 4*E≤a*b)
    (hr : 3*E≤r) (hc : q*c≤r) (hH : H<E)
    (hk : (a-k)*(b-k)<E)
    (hp : 2*k*(r-H)<c*(E-H)+w*(r-H))
    (hd : E-H≤(q+1)*w) : a < 3*w := by
  have h₁ : a<2*k := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul (show a≤2*(a-k) by omega) (show b≤2*(b-k) by omega)
    linarith only [hk,h₀,he]
  have h₂ : (q+1)*c ≤ 2*(r-H) := by
    rw [Nat.add_mul,Nat.one_mul]
    have h₀ := Nat.mul_le_mul_right c hq
    omega
  have h₃ := Nat.mul_le_mul_right w h₂
  have h₄ := Nat.mul_le_mul_left c hd
  suffices h : 2*k*(r-H)<3*w*(r-H) from h₁.trans (Nat.lt_of_mul_lt_mul_right h)
  linarith only [hp,h₃,h₄]

theorem gap_sign40 (_h₀ : 0<c) (ht : t≤c) (hq : 800≤q)
    (hw : 0<w) (hm : M+w=t) (hd : g+w+H=E) (hH : 3*H≤r)
    (hr : q*c≤r) (hc : r*t<E*c+t+c) (h : c*H<H*w+r*M) :
    q*w≤2*g := by
  suffices h₁ : q*w*c<2*g*c from (Nat.lt_of_mul_lt_mul_right h₁).le
  have h₂ := congrArg (fun x : ℕ => r*x) hm
  have h₃ := congrArg (fun x : ℕ => c*x) hd
  have h₄ := Nat.mul_le_mul_right w hH
  have h₅ := Nat.mul_le_mul_right w hr
  have h₆ := Nat.mul_le_mul_right (w*c) hq
  have h₇ := Nat.le_mul_of_pos_left c hw
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,hc,h,ht,Nat.zero_le c]

theorem product_sign40 (h₀ : 0<a) (hb : b≤2*a) (hq : 800≤q)
    (hw : a<3*w) (he : a≤7*e) (hg : q*w≤2*g) :
    (a+b+(a+b))*(a+b) < e*g := by
  have h₁ := Nat.mul_le_mul (show a+b+(a+b)≤6*a by omega) (show a+b≤3*a by omega)
  have h₂ := Nat.mul_le_mul_left (a*a) hq
  have h₃ := Nat.mul_le_mul_left (q*a) hw.le
  have h₄ := Nat.mul_le_mul_left (q*w) he
  have h₅ := Nat.mul_le_mul_left e hg
  linarith only [h₁,h₂,h₃,h₄,h₅,Nat.mul_pos h₀ h₀]

theorem slots_sign40 (h₀ : 0<p) (hp : 13*q≤10*p) (hv : 8*v≤M)
    (h : 10*H≤11*q*M) :
    H+p*v < p*(M+1) := by
  have h₁ := Nat.mul_le_mul_right M hp
  have h₂ := Nat.mul_le_mul_left p hv
  linarith only [h₀,h₁,h₂,h,Nat.zero_le (q*M)]

theorem record_sign40 (hq : 800≤q) (ha : 1000*q≤a)
    (hm : a<10*M) (hv : M≤9*v) (hw : w≤3*a)
    (he : e≤a) (h : 10*H≤11*q*M) :
    e+H+w+1≤v*v := by
  have h₁ := Nat.mul_le_mul hv hv
  have h₂ := Nat.mul_le_mul_left M (show 100*q≤M by omega)
  have h₃ := Nat.mul_le_mul_left M hq
  linarith only [h₁,h₂,h₃,hm,hw,he,h,show 1≤M by omega]

theorem pencil_sign40 (he : 0<e) (he' : 6*e≤a) (ha : 0<b) (hr : 3*(a*b)≤4*r) :
    e*(a*b) < (r-1-e+1)*(3*e-e) := by
  have h₁ := Nat.le_mul_of_pos_right a ha
  have h₂ := Nat.mul_lt_mul_of_pos_left (show a*b < 2*(r-1-e+1) by omega) he
  rw [show 3*e-e=2*e by omega]
  linarith only [h₂]

#print axioms scale_sign40
#print axioms height_sign40
#print axioms width_sign40
#print axioms gap_sign40
#print axioms product_sign40
#print axioms slots_sign40
#print axioms record_sign40
#print axioms pencil_sign40
end RectangularH3.FortyEight

/-! Integer signs for the low-threshold balanced extension. -/
namespace RectangularH3.FortyEight
variable {a b t c q r E M H w p e v g k u : ℕ}

theorem deep_scale41 (hq : 16≤q) (ha : 384*q≤a) (_ht : 0<t)
    (hb : t≤2*b) (hr : r+E=a*b) (he : E<(q+1)*t) (hc : r*t<E*c+t+c) :
    143*t≤c ∧ 144*E≤a*b ∧ 143*E≤r := by
  have h₀ := Nat.mul_le_mul_left (q+1) hb
  have h₁ := Nat.mul_le_mul_right b (show 288*(q+1)≤a by omega)
  have h₂ : 144*E ≤ a*b := by linarith only [h₀,h₁,he]
  refine ⟨?_,h₂,by omega⟩
  have h₃ : a*b < (q+1)*(t+c) := by
    suffices h : a*b*t < (q+1)*(t+c)*t from Nat.lt_of_mul_lt_mul_right h
    have h₄ := Nat.mul_le_mul_right (t+c) (show E+1≤(q+1)*t by omega)
    rw [← hr]
    linarith only [hc,h₄]
  by_contra! hn
  have h₄ := Nat.mul_le_mul_left (q+1) (show t+c≤288*b by omega)
  linarith only [h₁,h₃,h₄]

theorem deep_height41 (hq : 16≤q) (hc : 143*t≤c)
    (hr : r≤c*(q+1)) (hw : w≤t) (h : c*H<H*w+r*M) :
    10*H≤11*q*M := by
  suffices hx : 10*H*c<11*q*M*c from (Nat.lt_of_mul_lt_mul_right hx).le
  have h₁ := Nat.mul_le_mul_left H (show 143*w≤c by omega)
  have h₂ := Nat.mul_le_mul_right M hr
  have h₃ := Nat.mul_le_mul_right (M*c) hq
  linarith only [h,h₁,h₂,h₃,Nat.zero_le (M*c)]

theorem deep_polar41 (hab : a≤b) (he : 144*E≤a*b) (hk : (a-k)*(b-k)<E) :
    11*a<12*k := by
  by_contra! hn
  have h₀ := Nat.mul_le_mul (show a≤12*(a-k) by omega) (show b≤12*(b-k) by omega)
  linarith only [hk,h₀,he]

theorem deep_width41 (hq : 16≤q) (ha : 11*a<12*k)
    (hr : 143*E≤r) (hc : q*c≤r) (hH : H<E)
    (hp : 2*k*(r-H)<c*(E-H)+w*(r-H))
    (hd : E-H≤(q+1)*w) : 6*a<7*w := by
  have h₂ : 10*((q+1)*c) ≤ 11*(r-H) := by
    rw [Nat.add_mul,Nat.one_mul]
    have h₀ := Nat.mul_le_mul_right c hq
    omega
  have h₃ := Nat.mul_le_mul_right w h₂
  have h₄ := Nat.mul_le_mul_left c hd
  have h₅ : 20*k < 21*w := by
    suffices h : 20*k*(r-H)<21*w*(r-H) from Nat.lt_of_mul_lt_mul_right h
    linarith only [hp,h₃,h₄]
  omega

theorem deep_gap41 (ht : t≤c) (hq : 16≤q)
    (hw : 5≤w) (hm : M+w=t) (hd : g+w+H=E) (hH : 143*H≤r)
    (hr : q*c≤r) (hc : r*t<E*c+t+c) (h : c*H<H*w+r*M) :
    9*(q*w)≤10*g := by
  suffices h₁ : 9*(q*w)*c<10*g*c from (Nat.lt_of_mul_lt_mul_right h₁).le
  have h₂ := congrArg (fun x : ℕ => r*x) hm
  have h₃ := congrArg (fun x : ℕ => c*x) hd
  have h₄ := Nat.mul_le_mul_right w hH
  have h₅ := Nat.mul_le_mul_right w hr
  have h₆ := Nat.mul_le_mul_right (w*c) hq
  have h₇ := Nat.mul_le_mul_right c hw
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,hc,h,ht,Nat.zero_le c]

theorem deep_product41 (h₀ : 0<a) (hb : b≤2*a) (hq : 16≤q)
    (hw : 6*a<7*w) (he : 41*a≤100*e) (hg : 9*(q*w)≤10*g) :
    (a+b)*(a+b) < 2*(e*g) := by
  have h₁ := Nat.mul_le_mul (show a+b≤3*a by omega) (show a+b≤3*a by omega)
  have h₂ := Nat.mul_le_mul_left (a*a) hq
  have h₃ := Nat.mul_le_mul_left (q*a) hw.le
  have h₄ := Nat.mul_le_mul_left (q*w) he
  have h₅ := Nat.mul_le_mul_left e hg
  linarith only [h₁,h₂,h₃,h₄,h₅,Nat.mul_pos h₀ h₀]

theorem deep_slots41 (h₀ : 0<p) (hp : 9*q≤7*p) (hv : 8*v≤M)
    (h : 10*H≤11*q*M) :
    H+p*v < p*(M+1) := by
  have h₁ := Nat.mul_le_mul_right M hp
  have h₂ := Nat.mul_le_mul_left p hv
  linarith only [h₀,h₁,h₂,h,Nat.zero_le (q*M)]

theorem deep_record41 (hq : 16≤q) (ha : 384*q≤a)
    (hm : a<3*M) (hv : 10*M≤81*v) (hw : w≤3*a)
    (he : e≤a) (h : 10*H≤11*q*M) :
    e+H+w+1≤v*v := by
  have h₁ := Nat.mul_le_mul hv hv
  have h₂ := Nat.mul_le_mul_left M (show 128*q≤M by omega)
  have h₃ := Nat.mul_le_mul_left M hq
  linarith only [h₁,h₂,h₃,hm,hw,he,h,show 1≤M by omega]

theorem deep_pencil41 (hu : 0<u) (hu' : 12*u≤a) (hb : 32≤b)
    (hr : r+E=a*b) (hE : 143*E≤r) (hp : p≤a) :
    (5*u)*(a*b) < (r-p-5*u+1)*(11*u-5*u) := by
  have h₁ := Nat.mul_le_mul_left a hb
  have h₂ := Nat.mul_lt_mul_of_pos_left (show 5*(a*b) < 6*(r-p-5*u+1) by omega) hu
  rw [show 11*u-5*u=6*u by omega]
  linarith only [h₂]

theorem deep_contact41 (h₀ : 0<a) (h₁ : 0<w) (hq : 0<q)
    (he : 41*a≤100*e) (hg : 9*(q*w)≤10*g) (hH : 10*H≤11*q*M)
    (h : e*(g+w)≤(H+e)*w) : a<3*M := by
  by_contra! hn
  have h₂ := Nat.mul_le_mul_left (q*w) he
  have h₃ := Nat.mul_le_mul_left e hg
  have h₄ := Nat.mul_le_mul_right w hH
  have h₅ := Nat.mul_le_mul_left (q*w) hn
  linarith only [h,h₂,h₃,h₄,h₅,Nat.mul_pos (Nat.mul_pos hq h₁) h₀]

#print axioms deep_scale41
#print axioms deep_height41
#print axioms deep_polar41
#print axioms deep_width41
#print axioms deep_gap41
#print axioms deep_product41
#print axioms deep_slots41
#print axioms deep_record41
#print axioms deep_pencil41
#print axioms deep_contact41
end RectangularH3.FortyEight
