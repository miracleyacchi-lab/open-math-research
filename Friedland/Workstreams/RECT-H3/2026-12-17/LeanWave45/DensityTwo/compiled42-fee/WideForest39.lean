import EchoForestRoute39

/-! Positive-unit packets for arbitrary offsets. The width condition
depends on the distance to the previous charge; at integral price this
distance is j. There is no congruence restriction on b at offsets ≤s+1. -/
namespace RectangularH3.Wide29.Forest39
variable {s j A R n c b δ l κ : ℕ}

/-- Exact whole-label bounds from the strict ceiling. -/
theorem labels (hd : 1≤δ) (hc : b<c) (hl : (δ+2)*l≤b)
    (v : (j*(b+s)+δ)*c≤R*(b+s))
    (x : R*(b+s)<(j*(b+s)+δ+1)*c+(b+s)) :
    j*c+(R-j*c)=R ∧ δ*c≤(R-j*c)*(b+s) ∧ (R-j*c)*l≤c := by
  rw [Nat.add_mul,show j*(b+s)*c=j*c*(b+s) by ring] at v
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,show j*(b+s)*c=j*c*(b+s) by ring] at x
  have hr : j*c<R := by
    by_contra h
    have a := Nat.mul_le_mul_right (b+s) (show R≤j*c by omega)
    have z := Nat.mul_le_mul_right c hd
    omega
  have e := Nat.sub_mul R (j*c) (b+s)
  refine ⟨by omega,by omega,?_⟩
  let N := R-j*c
  have t := Nat.mul_le_mul_left (N-1) (show (δ+2)*l≤b+s by omega)
  rw [Nat.mul_left_comm (N-1) (δ+2),Nat.sub_mul N 1 (b+s),Nat.one_mul] at t
  apply Nat.le_of_mul_le_mul_left _ (show 0<δ+2 by omega)
  change (δ+2)*(N*l)≤(δ+2)*c
  rw [show N*l=(N-1)*l+l by rw [←Nat.succ_mul];congr 1;unfold N;omega,
    Nat.mul_add,Nat.add_mul δ 2 c]
  unfold N at *
  omega

theorem affordable (ha : A+j=s+2) (hd : 1≤δ) (hr : R+j*s+δ=A*b)
    (hn : j*c+n=R) (hv : δ*c≤n*(b+s))
    (gap : ∀ x : ℕ, j*x<A*δ → j*x+κ≤A*δ)
    (wide : (s+2)*δ*(j*s+δ)≤κ*j*b) : A*δ≤j*n := by
  by_contra h
  have g := gap n (by omega)
  have z : A*δ*b≤j*n*b+(n+δ)*(j*s+δ) := by
    calc
      _ = j*(δ*c)+δ*(n+j*s+δ) := by rw [Nat.mul_right_comm,←hr,←hn];ring
      _ ≤ j*(n*(b+s))+δ*(n+j*s+δ) :=
        Nat.add_le_add (Nat.mul_le_mul_left j hv) le_rfl
      _ = _ := by ring
  have a := Nat.mul_le_mul_right b g
  rw [Nat.add_mul] at a
  have w : j*(n+δ)<(s+2)*δ := by rw [←ha,Nat.add_mul,Nat.mul_add];omega
  have u := Nat.mul_lt_mul_of_pos_right w (show 0<j*s+δ by omega)
  have t := Nat.mul_le_mul_left j (show κ*b≤(n+δ)*(j*s+δ) by omega)
  rw [←Nat.mul_assoc j κ,Nat.mul_comm j κ,←Nat.mul_assoc j (n+δ)] at t
  omega

theorem tail (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hl : 2≤l) (hb : (δ+2)*l≤b) (rem : (b+s)%δ≤s)
    (cost : (s+2-j)*δ≤j*(expected (s+2) b c-j*c))
    (G : ∀ q, l≤q → q≤(b+s)/δ → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  obtain ⟨hn,_,h₁⟩ := labels hd H.ordered₂ hb hv hx
  let n := expected (s+2) b c-j*c
  let h := (b+s)/δ
  have q := Nat.mod_add_div (b+s) δ
  change (b+s)%δ+δ*h=b+s at q
  have h₂ : c≤n*h := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<j by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<δ by omega)
    calc
      _ ≤ δ*((s+2-j)*b) := Nat.mul_le_mul_left _ (by omega)
      _ = ((s+2-j)*δ)*b := by ring
      _ ≤ (j*n)*(δ*h) := Nat.mul_le_mul cost (by omega)
      _ = _ := by ring
  have p := Nat.mul_le_mul_right h hd
  have u := Nat.mul_le_mul_right l (show δ≤δ+2 by omega)
  exact assigned hj ht hr hl
    (Nat.le_of_mul_le_mul_left (by omega : δ*l≤δ*h) (by omega)) (by omega)
    (by omega) h₁ h₂ hn.le G

theorem wide_tail (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hl : 2≤l) (hb : (δ+2)*l≤b)
    (rem : δ≤s+1 ∨ (b+s)%δ≤s)
    (gap : ∀ x : ℕ, j*x<(s+2-j)*δ → j*x+κ≤(s+2-j)*δ)
    (wide : (s+2)*δ*(j*s+δ)≤κ*j*b)
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H ht he
  obtain ⟨hn,hc,_⟩ := labels hd H.ordered₂ hb hv hx
  have g := Nat.mod_lt (b+s) (show 0<δ by omega)
  exact tail H hj ht he hd hl hb (by omega)
    (affordable (Nat.sub_add_cancel (by omega)) hd hr hn hc gap wide) (fun q h _ => G q h)

theorem gap_whole (h : j∣A*δ) : ∀ x : ℕ, j*x<A*δ → j*x+j≤A*δ := by
  obtain ⟨y,hy⟩ := h
  rw [hy]
  intro x hx
  have u : x<y := Nat.lt_of_mul_lt_mul_left hx
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ u

#print axioms labels
#print axioms affordable
#print axioms tail
#print axioms wide_tail
#print axioms gap_whole
end RectangularH3.Wide29.Forest39
