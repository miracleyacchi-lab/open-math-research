import Mathlib.Tactic.Linarith

/-! Exact first-layer arithmetic for the shared-tail batches. The
quantity f here is E−L, not the quadratic layer function. -/
namespace RectangularH3.FortyEight
variable {a b c t f r d n h k H M w g : ℕ}

theorem first_batches57 (ha : 44≤a) (hb : 44*a≤b) (hf : 4≤f)
    (hd : d+2=a+f) (he : 10*f≤3*t) (ht : t≤a+b) (htb : b≤t) :
    ∃ n h, 0<n ∧ 0<h ∧ 2*n+1≤a ∧ n*h+(h+2)*d≤b ∧
      ((100*f≤t ∧ 111*t≤100*(n*h)*f) ∨ 37*t≤20*(n*h)*f) := by
  let n := (a-1)/2
  let h := (b-2*d)/(n+d)
  have hn : 21≤n ∧ 2*n+1≤a ∧ a≤2*n+2 := by unfold n;omega
  have h₀ := Nat.mod_add_div (b-2*d) (n+d)
  have h₁ := Nat.mod_lt (b-2*d) (by omega : 0<n+d)
  change (b-2*d)%(n+d)+(n+d)*h = _ at h₀
  have h₂ : h*(n+d)+n+3*d>b := by rw [Nat.mul_comm h];omega
  have h₃ : 0<h := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at h₂
    omega
  refine ⟨n,h,by omega,h₃,hn.2.1,?_,?_⟩
  · rw [Nat.add_mul h,Nat.mul_comm h d,← Nat.add_assoc,← Nat.add_mul]
    omega
  by_cases hsmall : f≤7
  · have h₄ : 4*n*f≥5*(n+d) := by
      have hx := Nat.mul_le_mul_left n hf
      have hy := Nat.mul_le_mul_right f hn.1
      linarith only [hx,hy,hn.2.2,hd,Nat.zero_le f]
    have h₅ : 111*t≤125*h*(n+d) := by
      linarith only [h₂,hn.2.1,ha,hd,hb,ht,hsmall]
    left
    refine ⟨by omega,?_⟩
    linarith only [h₅,Nat.mul_le_mul_right h h₄]
  right
  by_cases hmid : f≤a
  · have h₄ : 9*(n+d)≤4*n*f := by
      have hx := Nat.mul_le_mul_left n (by omega : 8≤f)
      have hy := Nat.mul_le_mul_right f hn.1
      linarith only [hx,hy,hn.2.2,hd,Nat.zero_le f]
    have h₅ : 37*t≤45*h*(n+d) := by
      linarith only [h₂,hn.2.1,ha,hd,hb,ht,hmid]
    linarith only [h₅,Nat.mul_le_mul_right h h₄]
  · have h₄ : 8*(n+d)≤n*f := by
      have hx := Nat.mul_le_mul_right f hn.1
      linarith only [hx,hn.2.1,hd,hmid,Nat.zero_le f]
    by_cases hd₀ : 4*d≤b
    · have h₅ : 37*t≤160*h*(n+d) := by
        linarith only [h₂,hn.2.1,hb,hd₀,ht,Nat.zero_le a]
      linarith only [h₅,Nat.mul_le_mul_right h h₄]
    · have h₅ := Nat.mul_le_mul_right f hn.1
      have h₆ := Nat.mul_le_mul_right (n*f) h₃
      linarith only [h₅,h₆,hd₀,hd,hb,ht,Nat.zero_le a]

theorem batch_scale57 (ha : 44≤a) (hb : 44*a≤b) (ht : 400≤t) (hu : t≤a+b)
    (hf : 10*f≤3*t) (hr : r+(t+f)=a*b)
    (hs : r*t<(t+f)*c+t+c) : 32*t≤c := by
  have hx : 400*r≤521*c+400 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<t by omega)
    have hz := Nat.mul_le_mul_right c ht
    linarith only [hs,hz,Nat.mul_le_mul_right c hf]
  have hy := Nat.mul_le_mul_right b ha
  omega

theorem shifted_price57 (ht : 0<t) (hc : 32*t≤c) (hm : 0<M)
    (hM : M+w=t) (hH : H+w+g=t+f) (hr : (t+f)*c≤r*t)
    (hs : r*t<(t+f)*c+t+c)
    (hp : r*(t+c)+c*H+M*w < (r+(t+f))*c+(r*M+H*w)) :
    31*f*w ≤ 32*t*g ∧ 31*t*H ≤ 32*(t+f+2)*M := by
  have hw : w≤t := by omega
  have h₀ : r*w+t*w+g*w < (t+f)*w+c*w+c*g := by
    have hx := congrArg (fun x => r*x) hM
    have hy := congrArg (fun x => c*x) hH
    have hz := congrArg (fun x => w*x) hH
    have hv := congrArg (fun x => w*x) hM
    linarith only [hx,hy,hz,hv,hp]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<c by omega)
    have hx := Nat.mul_lt_mul_of_pos_left h₀ ht
    have hy := Nat.mul_le_mul_right w hr
    have hz := Nat.mul_le_mul_right (f*w) hc
    linarith only [hx,hy,hz,Nat.zero_le (g*w*t)]
  · apply Nat.le_of_mul_le_mul_left _ (show 0<c by omega)
    have hx : c*H<r*M+H*w := by
      linarith only [hp,hr,Nat.zero_le (M*w)]
    have hy := Nat.mul_lt_mul_of_pos_left hx ht
    have hz := Nat.mul_le_mul_right (t*H) (show 32*w≤c by omega)
    have hv := Nat.mul_lt_mul_of_pos_right hs hm
    have hu := Nat.mul_le_mul_right M (show t≤c by omega)
    linarith only [hy,hz,hv,hu]

theorem batch_clash57 (ht : 400≤t) (_hf : 4≤f) (he : 10*f≤3*t)
    (hm : 0<M) (hg : 0<g)
    (hw : 31*f*w≤32*t*g) (hh : 31*t*H≤32*(t+f+2)*M)
    (hk : (100*f≤t ∧ 111*t≤100*k*f) ∨ 37*t≤20*k*f) :
    H*(g+w)<k*M*g := by
  have hp : 0<t*M*g := Nat.mul_pos (Nat.mul_pos (by omega) hm) hg
  rcases hk with ⟨hs,hs'⟩|hs'
  · have h₁ : 20*H≤21*M := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
      have hx := Nat.mul_le_mul_right M (show 640*(t+f+2)≤651*t by omega)
      linarith only [hx,hh]
    have h₂ : 20*f*(g+w)≤21*t*g := by
      linarith only [hw,Nat.mul_le_mul_right g hs,Nat.zero_le (t*g)]
    have h₃ := Nat.mul_le_mul h₁ h₂
    have h₄ := Nat.mul_le_mul_right (M*g) hs'
    apply Nat.lt_of_mul_lt_mul_left (a:=f)
    linarith only [h₃,h₄,hp]
  · have h₁ : 40*H≤54*M := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<t by omega)
      have hx := Nat.mul_le_mul_right M (show 1280*(t+f+2)≤1674*t by omega)
      linarith only [hx,hh]
    have h₂ : 40*f*(g+w)≤54*t*g := by
      linarith only [hw,Nat.mul_le_mul_right g he,Nat.zero_le (t*g)]
    have h₃ := Nat.mul_le_mul h₁ h₂
    have h₄ := Nat.mul_le_mul_right (M*g) hs'
    apply Nat.lt_of_mul_lt_mul_left (a:=f)
    linarith only [h₃,h₄,hp]

#print axioms first_batches57
#print axioms batch_scale57
#print axioms shifted_price57
#print axioms batch_clash57
end RectangularH3.FortyEight
