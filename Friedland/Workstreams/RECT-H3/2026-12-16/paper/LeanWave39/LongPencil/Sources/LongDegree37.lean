import AspectTerminal36

/-! An elementary integer choice of an unbounded even mixed order.
No logarithm or asymptotic threshold is needed. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b t c E r M H D w K Q B s d : ℕ}

def order37 (s : ℕ) := (s+3)+(s+3)

theorem order_step37 (s : ℕ) : order37 (s+1)=order37 s+2 := by unfold order37;omega

theorem order_poly37 (s : ℕ) :
    8*order37 s*order37 s ≤ 3^(order37 s) ∧
    8*order37 s*order37 s*order37 s ≤ 16*3^(order37 s) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h : order37 s+2 ≤ 2*order37 s := by unfold order37;omega
    have h₂ := Nat.mul_le_mul h h
    have h₃ := Nat.mul_le_mul h₂ h
    rw [order_step37,pow_add]
    exact ⟨by linarith only [h₂,ih.1,Nat.zero_le (3^(order37 s))],
      by linarith only [h₃,ih.2,Nat.zero_le (3^(order37 s))]⟩

theorem order_exp37 (hk : 16≤K) (s : ℕ) :
    3^(order37 (s+1)) ≤ 112*order37 (s+1)*K^(s+1) := by
  induction s with
  | zero =>
    change 6561 ≤ 896*K^1
    rw [pow_one]
    omega
  | succ s ih =>
    have h : 9*order37 (s+1) ≤ (order37 (s+1)+2)*K := by
      have h₁ := Nat.mul_le_mul_left (order37 (s+1)+2) hk
      linarith only [h₁,Nat.zero_le (order37 (s+1))]
    have h₂ := Nat.mul_le_mul_right (K^(s+1)) h
    rw [order_step37 (s+1),pow_add,pow_succ K (s+1)]
    linarith only [h₂,ih]

theorem order_fit37 (hk : 16≤K) (ha : 16*K≤a)
    (hsize : 14*t≤a*K)
    (hmin : ∀ m<s, K^(m+3)<t) :
    3^(order37 s)*K ≤ 8*order37 s*a := by
  cases s with
  | zero =>
    change 729*K ≤ 48*a
    omega
  | succ s =>
    have h₀ := Nat.mul_le_mul_left (8*order37 (s+1))
      (show 14*K^(s+3)≤a*K by have := hmin s (by omega);omega)
    rw [show s+3=s+1+2 by omega,pow_add,pow_two] at h₀
    have h₁ := Nat.mul_le_mul_right (K*K) (order_exp37 hk s)
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<K)
    linarith only [h₀,h₁]

theorem degree_exists37 (hk : 16≤K) (t : ℕ) :
    ∃ s : ℕ, t≤K^(s+3) := by
  have h : t+3 < K^(t+3) := Nat.lt_pow_self (by omega : 1<K)
  exact ⟨t,by omega⟩

noncomputable def index37 (K t : ℕ) : ℕ :=
  if hk : 16 ≤ K then Nat.find (degree_exists37 hk t) else 0

def degree37 (K t : ℕ) := order37 (index37 K t)

theorem degree_upper37 (hk : 16≤K) (ht : t≤K^(s+3)) :
    degree37 K t ≤ order37 s := by
  have h : index37 K t ≤ s := by
    rw [index37,dif_pos hk]
    exact Nat.find_min' (degree_exists37 hk t) ht
  unfold degree37 order37
  omega

theorem order_limits37 (hk : 16≤K)
    (hr : 3^(order37 s)*K ≤ 8*order37 s*a) :
    order37 s*order37 s ≤ a ∧ order37 s*K ≤ a := by
  obtain ⟨h₁,h₂⟩ := order_poly37 s
  have h₃ := Nat.mul_le_mul_right K h₁
  have h₄ := Nat.mul_le_mul_right (3^(order37 s)) hk
  have hp : 0 < 8*order37 s := by unfold order37;omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [hr,h₂,h₄]
  · apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [hr,h₃]

theorem degree_bounds37 (hk : 16≤K) (ha : 16*K≤a)
    (hb : a≤b) (ht : b≤t) (hsize : 14*t≤a*K) :
    let d := degree37 K t
    6≤d ∧ d*d ≤ b ∧ d*K ≤ a ∧ 3^d*K ≤ 8*d*a ∧ 3*(a*b) ≤ 4*K^d := by
  let s := index37 K t
  have hmin : ∀ m<s, K^(m+3)<t := by
    intro m hm
    unfold s index37 at hm
    rw [dif_pos hk] at hm
    exact Nat.lt_of_not_ge (Nat.find_min (degree_exists37 hk t) hm)
  have ht' : t ≤ K^(s+3) := by
    unfold s index37
    rw [dif_pos hk]
    exact Nat.find_spec (degree_exists37 hk t)
  have hr := order_fit37 hk ha hsize hmin
  obtain ⟨hd₁,hd₂⟩ := order_limits37 hk hr
  refine ⟨by unfold degree37 order37;omega,hd₁.trans hb,hd₂,hr,?_⟩
  change 3*(a*b) ≤ 4*K^((s+3)+(s+3))
  rw [pow_add]
  have hh := Nat.mul_le_mul ((hb.trans ht).trans ht') (ht.trans ht')
  linarith only [hh,Nat.zero_le (a*b)]

theorem degree_axis37 (hs : Strict a b c) (hk : 16≤K)
    (hKK : K*K ≤ L a b) (hQ : 16*L a b*L a b ≤ (c-L a b)*(K*K))
    (he : deficit a b c+B=K*(L a b+1-K)) (hB : 8*B ≤ K*K) :
    16*K≤a ∧ 14*L a b ≤ a*K := by
  let t := L a b
  let E := deficit a b c
  let Q := c-t
  have ha := hs.first
  have hb := hs.ordered₁
  have h₀ : 0 < t ∧ b ≤ t := by unfold t L;omega
  change K*K ≤ t at hKK
  change 16*t*t ≤ Q*(K*K) at hQ
  change E+B = K*(t+1-K) at he
  have h₁ := Nat.mul_le_mul_right t hk
  have h₂ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 16] at h₂
  have h₃ : E+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_add,Nat.mul_one]
  have h₄ : 8*K*t ≤ 9*E := by linarith only [hB,h₁,h₃,hKK,Nat.zero_le K,Nat.zero_le t]
  have h₅ := Nat.mul_le_mul_left Q hKK
  have h₆ := Nat.le_of_mul_le_mul_right (hQ.trans h₅) h₀.1
  have hc : 17*t≤c := by unfold Q at h₆;omega
  have h₇ : 18*E ≤ a*b := deficit_scale32 (q:=18) hs (by omega)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    linarith only [h₄,h₇,Nat.mul_le_mul_left K h₀.2]
  · have h₈ : E*c ≤ a*b*t := (critical34 hs).trans
      (Nat.mul_le_mul_right t (expected_pos_lt_product hs).2.le)
    have h₉ := Nat.mul_le_mul_right Q h₄
    have h₁₀ := Nat.mul_le_mul_left E (show Q≤c by unfold Q;omega)
    have h₁₁ : 8*K*Q ≤ 9*(a*b) := by
      apply Nat.le_of_mul_le_mul_right _ h₀.1
      linarith only [h₈,h₉,h₁₀]
    have h₁₂ := Nat.mul_le_mul_right K h₁₁
    have h₁₃ := Nat.mul_le_mul_left (a*K) h₀.2
    apply Nat.le_of_mul_le_mul_right _ h₀.1
    linarith only [hQ,h₁₂,h₁₃,Nat.zero_le (t*t)]

#print axioms order_poly37
#print axioms order_exp37
#print axioms order_fit37
#print axioms degree_upper37
#print axioms degree_bounds37
#print axioms degree_axis37
end
end RectangularH3.FortyEight
