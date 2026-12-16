import WidePrices33

/-! Exact rays with unbounded denominator, first axis, and excess
beyond any prescribed multiple of b. The first theorem supplies a
closed-form family and the second locates a strictly wide subfamily
outside the earlier denominator-two and denominator-three gates. -/
namespace RectangularH3.Wide29
variable {m s j : ℕ}

/-- a=m+2, t=s+2, p=(a−1)t−m. Then b=t((t+m)(j+1)+1)
and c=p(t(j+1)+1). In particular E/b=1+m/t. -/
theorem perfect_rays (hm : 2≤m) (s j : ℕ) :
    let a := m+2
    let t := s+2
    let p := (m+1)*(s+1)+1
    let k := (t+m)*(j+1)+1
    let b := t*k
    let c := p*(t*(j+1)+1)
    Strict a b c ∧ expected a b c=p*k ∧ deficit a b c=(t+m)*k ∧ SpanAt a b c := by
  intro a t p k b c
  have ht : 2≤t := by unfold t; omega
  have hk : t+m≤k := by
    unfold k
    rw [Nat.mul_add (t+m) j 1,Nat.mul_one]
    omega
  have hb : a≤b := by
    have hx := Nat.le_mul_of_pos_left k (by omega : 0<t)
    unfold a b
    omega
  have hbc : b<c := by
    have h : c=b+m*(t*s*(j+1)+s+1) := by unfold c b p k t;ring
    have hh := Nat.mul_pos (show 0<m by omega)
      (show 0<t*s*(j+1)+s+1 by omega)
    omega
  have hu : c<Upper a b := by
    have h : (m+1)*b=c+m*(m+2)*t*(j+1)+m := by unfold c b p k t;ring
    have ht' : 2≤m*(m+2)*t*(j+1) := by
      have h₁ := Nat.le_mul_of_pos_right m (by omega : 0<m+2)
      have h₂ := Nat.le_mul_of_pos_right (m*(m+2)) (by omega : 0<t)
      have h₃ := Nat.le_mul_of_pos_right (m*(m+2)*t) (by omega : 0<j+1)
      omega
    unfold Upper a
    rw [show m+2-1=m+1 by omega,Nat.mul_sub,Nat.mul_one]
    omega
  have H : Strict a b c := ⟨by unfold a;omega,hb,hbc,hu⟩
  have hs : (t+m)*k+p*k=a*b := by unfold a b p t;ring
  have hr : expected a b c=p*k := by
    have hp : 0<p*k := Nat.mul_pos (by unfold p;omega) (by omega)
    apply (ceil_eq_iff (by omega) hp).mpr
    have h : (a+b+c-2)*(p*k)=a*b*c := by
      rw [show a+b+c-2=b+m+c by unfold a;omega]
      calc
        _ = ((t+m)*(t*(j+1)+1)+c)*(p*k) := by
          rw [show b+m=(t+m)*(t*(j+1)+1) by unfold b k;ring]
        _ = ((t+m)*k+p*k)*c := by unfold c;ring
        _ = _ := by rw [hs]
    rw [Nat.mul_sub,Nat.mul_one]
    have hn : 0<a*b*c := Nat.mul_pos (Nat.mul_pos (by unfold a;omega) (by omega)) (by omega)
    omega
  have he : deficit a b c=(t+m)*k := by unfold deficit;rw [hr];omega
  refine ⟨H,hr,he,divisible_layer (k:=k) H (by omega : 0<t) ?_ rfl⟩
  rw [he,show a-2=m by unfold a;omega,Nat.add_mul]

theorem wide_miss (hj : 9≤j) :
    let b := 60*j+4
    let c := 148*j+37
    let R := expected 13 b c
    Strict 13 b c ∧ 65≤b ∧ 3*b<deficit 13 b c ∧
      ¬b∣2*R ∧ ¬b∣3*R ∧ ¬c∣2*R ∧ ¬c∣3*R ∧ SpanAt 13 b c := by
  intro b c R
  obtain ⟨H,hR,hE,h⟩ := perfect_rays (by decide : 2≤11) 2 (j-1)
  rw [Nat.sub_add_cancel (by omega : 1≤j)] at H hR hE h
  have hb : (2+2)*((2+2+11)*j+1)=b := by unfold b;omega
  have hc : ((11+1)*(2+1)+1)*((2+2)*j+1)=c := by unfold c;omega
  rw [hb,hc] at H hR hE h
  have miss {n d r : ℕ} (hl : d*r<n) (hu : n<(d+1)*r) : ¬ r ∣ n := by
    rintro ⟨i,hi⟩
    rw [hi,Nat.mul_comm r i] at hl hu
    have := Nat.lt_of_mul_lt_mul_right hl
    have := Nat.lt_of_mul_lt_mul_right hu
    omega
  change R=37*(15*j+1) at hR
  change deficit 13 b c=15*(15*j+1) at hE
  have h₁ : b=60*j+4 := rfl
  have h₂ : c=148*j+37 := rfl
  exact ⟨H,by omega,by omega,miss (d:=18) (by omega) (by omega),
     miss (d:=27) (by omega) (by omega),miss (d:=7) (by omega) (by omega),
     miss (d:=11) (by omega) (by omega),h⟩

#print axioms perfect_rays
#print axioms wide_miss
end RectangularH3.Wide29
