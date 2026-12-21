import CentralCyclicPrefix0027

namespace RectangularH3.V21Windows

def prefixWeight0027 (a b t m h i : ℤ) : ℤ :=
  let D := 2*m-b
  let A := m+D
  let Q := b-1
  let Z := m+t+a-(2*D+3)
  let x := ((i+1)*h)%a
  A*x+Q*((x+h)%a)+Z*((x+2*h)%a)

def prefixRemainder0027 (a h s i : ℤ) : ℤ :=
  let v := floorJump0027 a h (i+1)
  let w := floorJump0027 a h (i+2)
  (-a)*(v+w+v*w)+(i+3)*s%a

theorem prefix_closed_weight0027 (a b t m h s i : ℤ) :
    prefixClosed0027 a b t m h s i =
      -prefixWeight0027 a b t m h i+prefixRemainder0027 a h s i := by
  unfold prefixClosed0027 prefixWeight0027 prefixRemainder0027
  dsimp only
  rw [Int.emod_add_emod, Int.emod_add_emod]
  rw [show (i+1)*h+h=(i+2)*h by ring, show (i+1)*h+2*h=(i+3)*h by ring]
  simp only [Int.add_assoc, show (1:ℤ)+1=2 by decide, show (2:ℤ)+1=3 by decide]
  ring

theorem prefix_remainder_bounded0027 {a h s i : ℤ} (ha : 0<a) (hh : 0≤h) (hla : h<a) :
    -3*a ≤ prefixRemainder0027 a h s i ∧ prefixRemainder0027 a h s i < a := by
  unfold prefixRemainder0027
  dsimp only
  have h₀ := Int.emod_nonneg ((i+3)*s) (ne_of_gt ha)
  have h₁ := Int.emod_lt_of_pos ((i+3)*s) ha
  rcases floor_jump_zero_or_one0027 (i:=i+1) ha hh hla with hv|hv <;>
    rcases floor_jump_zero_or_one0027 (i:=i+2) ha hh hla with hw|hw <;>
    rw [hv,hw] <;> norm_num <;> omega

/-- Signed (81) in the direction needed after taking a minimum: the positive
weight at the reference index is subtracted at the test index. -/
theorem prefix_closed_spread0027 {a b t m h s i p : ℤ}
    (ha : 0<a) (hh : 0≤h) (hla : h<a) :
    prefixClosed0027 a b t m h s i-prefixClosed0027 a b t m h s p ≤
      prefixWeight0027 a b t m h p-prefixWeight0027 a b t m h i+4*a := by
  rw [prefix_closed_weight0027,prefix_closed_weight0027]
  have hi := (prefix_remainder_bounded0027 (s:=s) (i:=i) ha hh hla).2
  have hp := (prefix_remainder_bounded0027 (s:=s) (i:=p) ha hh hla).1
  omega

/-- The arithmetic local difference forces the same cumulative sequence as
the raw k=2 schedule; it is not enough to check unrelated C-values. -/
def prefixScaled0027 (a b t m h : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let L := a+b-2
    let c := L+t
    let r := a*m+h
    let s := r*L-c*(a*b-r)
    let D := 2*m-b
    let u := floorJump0027 a h (n:ℤ)
    let v := floorJump0027 a h ((n:ℤ)+1)
    let w := floorJump0027 a h ((n:ℤ)+2)
    let S := (m+u)*(D+u+v)
    let demand := (b-m-w)*(c-b-D-v-w)-(r-b-D-v-w)+floorJump0027 a s ((n:ℤ)+2)
    prefixScaled0027 a b t m h n + a*(S-demand)

theorem prefix_accumulated_eq0027 (a b t m h : ℤ) (n : ℕ)
    (ha : 0<a) (hh : 0≤h) (hla : h<a) :
    let L := a+b-2
    let c := L+t
    let r := a*m+h
    let s := r*L-c*(a*b-r)
    prefixScaled0027 a b t m h n =
      prefixClosed0027 a b t m h s ((n:ℤ)-1)-prefixClosed0027 a b t m h s (-1) := by
  induction n with
  | zero => simp [prefixScaled0027]
  | succ n ih =>
    dsimp only at ih ⊢
    have hd := prefix_closed_diff0027 a b t m h (n:ℤ) ha hh hla
    dsimp only at hd
    rw [prefixScaled0027,ih]
    rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega]
    omega

private theorem balanced_jump_cycle0027 (a h i : ℤ) (ha : a≠0) :
    floorJump0027 a h (i+a) = floorJump0027 a h i := by
  unfold floorJump0027
  rw [show (i+a+1)*h=(i+1)*h+h*a by ring,show (i+a)*h=i*h+h*a by ring]
  rw [Int.add_mul_ediv_right _ _ ha, Int.add_mul_ediv_right _ _ ha]
  ring

theorem prefix_closed_cycle0027 (a b t m h s i : ℤ) (ha : a≠0) :
    prefixClosed0027 a b t m h s (i+a)=prefixClosed0027 a b t m h s i := by
  unfold prefixClosed0027
  dsimp only
  rw [show (i+a+1)*h=(i+1)*h+h*a by ring,
    show (i+a+1+1)*h=(i+1+1)*h+h*a by ring,
    show (i+a+2+1)*h=(i+2+1)*h+h*a by ring,
    show (i+a+3)*s=(i+3)*s+s*a by ring,
    show i+a+1=i+1+a by ring,show i+a+2=i+2+a by ring]
  simp only [Int.add_mul_emod_self_right, balanced_jump_cycle0027 _ _ _ ha]

/-- The full cyclic schedule returns to its original cumulative zero. -/
theorem prefix_actual_cycle_zero0027 (a : ℕ) (b t m h : ℤ)
    (ha : 0<(a:ℤ)) (hh : 0≤h) (hla : h<a) :
    prefixScaled0027 a b t m h a=0 := by
  rw [prefix_accumulated_eq0027 (a:ℤ) b t m h a ha hh hla]
  rw [show (a:ℤ)-1=(-1)+(a:ℤ) by ring, prefix_closed_cycle0027 _ _ _ _ _ _ _ (ne_of_gt ha)]
  simp

theorem prefix_scaled_spread0027 {a b t m h : ℤ} (i p : ℕ)
    (ha : 0<a) (hh : 0≤h) (hla : h<a) :
    prefixScaled0027 a b t m h (i+1)-prefixScaled0027 a b t m h (p+1) ≤
      prefixWeight0027 a b t m h p-prefixWeight0027 a b t m h i+4*a := by
  rw [prefix_accumulated_eq0027 a b t m h (i+1) ha hh hla,
    prefix_accumulated_eq0027 a b t m h (p+1) ha hh hla]
  rw [show ((i+1:ℕ):ℤ)-1=(i:ℤ) by omega,show ((p+1:ℕ):ℤ)-1=(p:ℤ) by omega]
  let L := a+b-2
  let c := L+t
  let r := a*m+h
  let s := r*L-c*(a*b-r)
  have hspread := prefix_closed_spread0027 (b:=b) (t:=t) (m:=m)
    (s:=s) (i:=(i:ℤ)) (p:=(p:ℤ)) ha hh hla
  change prefixClosed0027 a b t m h s i-prefixClosed0027 a b t m h s (-1) -
    (prefixClosed0027 a b t m h s p-prefixClosed0027 a b t m h s (-1)) ≤ _
  omega

#print axioms prefix_actual_cycle_zero0027
#print axioms prefix_scaled_spread0027
#print axioms prefix_closed_spread0027
#print axioms prefix_accumulated_eq0027

end RectangularH3.V21Windows
