import Std

namespace Erdos1052.AffinePath

/-- Store h-1 (h≥1) and w, including the possibility w=0. -/
structure Step where
  extraTwo : Nat
  five : Nat

def Step.mul (s : Step) := 2 ^ (s.extraTwo + 1) * 5 ^ s.five

def scale : List Step → Nat
  | [] => 1
  | s :: rest => s.mul * scale rest

def slack : List Step → Nat
  | [] => 0
  | s :: rest => (s.mul - 2) + s.mul * slack rest

def weighted : List Step → Nat
  | [] => 0
  | s :: rest => 2*s.extraTwo + 8*s.five + s.mul * weighted rest

/-- States are one below the actual labels, so every edge is subtraction-free. -/
inductive Follows : List Step → Nat → Nat → Prop
  | nil (y : Nat) : Follows [] y y
  | cons {s : Step} {ss : List Step} {x z y : Nat}
      (edge : x+2=s.mul*(z+1)) (rest : Follows ss z y) : Follows (s::ss) x y

private theorem two_linear (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem five_linear (k : Nat) : 4*k+1 ≤ 5^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem multiplier_lower (s : Step) : 2 + 2*s.extraTwo + 8*s.five ≤ s.mul := by
  have h := two_linear s.extraTwo
  have w := five_linear s.five
  have both := Nat.mul_le_mul h w
  unfold Step.mul
  rw [Nat.pow_succ]
  have eq : (s.extraTwo+1)*(4*s.five+1) =
      s.extraTwo*(4*s.five) + (s.extraTwo + 4*s.five+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  rw [eq] at both
  have hm : 2^s.extraTwo*2*5^s.five = (2^s.extraTwo*5^s.five)*2 := by ac_rfl
  rw [hm]
  omega

theorem scale_budget (ss : List Step) :
    scale ss = 2 ^ (ss.map (fun s => s.extraTwo+1)).sum *
      5 ^ (ss.map Step.five).sum := by
  induction ss with
  | nil => simp [scale]
  | cons s ss ih =>
    simp only [scale, Step.mul, List.map_cons, List.sum_cons, Nat.pow_add, ih]
    ac_rfl

theorem exact_affine {ss : List Step} {x y : Nat} (h : Follows ss x y) :
    x = scale ss*y + slack ss := by
  induction h with
  | nil y => simp [scale,slack]
  | @cons s ss x z y edge tail ih =>
    have ml := multiplier_lower s
    have zform : x = s.mul*z + (s.mul-2) := by
      rw [Nat.mul_add, Nat.mul_one] at edge; omega
    rw [zform, ih]
    simp only [scale, slack, Nat.mul_add, Nat.mul_assoc]
    omega

theorem weighted_slack (ss : List Step) : weighted ss ≤ slack ss := by
  induction ss with
  | nil => simp [weighted,slack]
  | cons s ss ih =>
    have a := multiplier_lower s
    exact Nat.add_le_add (by omega : 2*s.extraTwo+8*s.five ≤ s.mul-2)
      (Nat.mul_le_mul_left _ ih)

theorem slack_lt_scale (ss : List Step) : slack ss < scale ss := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have a := multiplier_lower s
    have le := Nat.mul_le_mul_left s.mul (show (slack ss)+1 ≤ scale ss by omega)
    rw [Nat.mul_add, Nat.mul_one] at le
    simp only [slack,scale]
    omega

theorem nonempty_size {s : Step} {ss : List Step} {x y : Nat}
    (h : Follows (s::ss) x y) :
    scale (s::ss)*y + 1 + weighted (s::ss) ≤ x+1 ∧
      x+1 < scale (s::ss)*(y+1) := by
  have eq := exact_affine h
  have lower := weighted_slack (s::ss)
  have a := multiplier_lower s
  have up := Nat.mul_le_mul_left s.mul (show (slack ss)+1 ≤ scale ss by
    have := slack_lt_scale ss; omega)
  rw [Nat.mul_add,Nat.mul_one] at up
  rw [Nat.mul_add, Nat.mul_one]
  simp only [slack,scale] at eq ⊢ lower
  omega

#print axioms exact_affine
#print axioms nonempty_size
#print axioms scale_budget
end Erdos1052.AffinePath
