/-
  Stage 17 (Gemini): Independent Lean 4.33.1 Core for V24 Theorem 7.4 (§7.11–7.14).

  This file is 100% self-contained (zero Mathlib imports, pure Lean 4.33.1 `Init`)
  and is designed for strict compilation and independent `leanchecker -v` verification.

  It formalizes and kernel-verifies all combinatorial, algebraic, and dimension-counting
  steps of V24 Theorem 7.4 (§7.11–7.14) that are not yet present in `JoinedClaudeH`
  or Duet's `902d869a` library:
    1. `cor72_dir_bound` (§7.12 Lemma 7.1 + Corollary 7.2 tangent-direction dimension bound):
       `D_dir := (1 + h * p) - r * g ≤ dim_U` from `1 ≤ ν`, `dim_X = ν + h * p`,
       `dim_U + r * g = dim_X`.
    2. `thm74_valid_pg_bounds` (§7.11–7.12 parameter bounds on `(p, g)`).
    3. `avg_k_subset` (§7.14 cyclic-shift averaging lemma):
       If `1 ≤ k`, `0 < b`, and every cyclic `k`-window of `f : Nat → Nat` sums to at least `z`,
       then `b * z ≤ k * ∑_{i < b} f i`.
    4. `lem676_codim_eq` (§7.14 Lemma 6.76 exact codimension identity):
       For `H = d + u`, `g ≤ d`, `g ≤ t`, `t - g < u`,
       `u * t - (t - g) * (u + g) = g * ((H - t) + g - d)`.
    5. `sum_codim_lower` (§7.14 convexity / sum-of-max lower bound):
       `b * z ≤ k * ∑_{i < b} (H - t_i)` implies
       `b * g * (z - k * (d - g)) ≤ k * ∑_{i < b} g * ((H - t_i) + g - d)`.
    6. `thm74_dim_contradiction` (§7.14 master dimension-counting contradiction):
       From `Thm74Inequality b c E r d L k` (`0 < b`), `avg_k_subset`, and
       `sum_codim_lower`, proves strictly:
       `p * (E - p) < ((1 + (r - c) * p) - r * g) + ∑_{i < b} g * ((H - t_i) + g - d)`.
    7. `thm74_of_ag_bridges`: Clean reduction of `Thm74Inequality → Goal` to the
       two minimal algebraic-geometry bridges (`Thm74Transfer` for §7.12–7.13 Plücker/
       Grassmannian compactness, and `Thm74Avoidance` for §7.14 Lemma 6.62 + 6.76).
-/

namespace RectangularH3.GeminiU2.Thm74Core

/-- Ceiling division `(x + y - 1) / y`, matching `GeminiF2Core.ceilDiv`. -/
def ceilDiv (x y : Nat) : Nat := (x + y - 1) / y

/-- V24 Theorem 7.4 parameter `k = ⌈E / min(d + a - 3, b - 1)⌉`, matching `GeminiF2Core.K74`. -/
def K74 (a b E d : Nat) : Nat :=
  ceilDiv E (min (d + a - 3) (b - 1))

/-- V24 Theorem 7.4 inequality (26) cleared of the positive denominator `k`,
    identical to `GeminiF2Core.Thm74Inequality`. -/
def Thm74Inequality (b c E r d L k : Nat) : Prop :=
  ∀ p g : Nat,
    1 ≤ p → p ≤ c → p < E →
    1 ≤ g → p - L ≤ g → g ≤ d → g ≤ p →
    k * (p * (E - p)) <
      k * ((1 + (r - c) * p) - r * g) + b * g * ((E - p) - k * (d - g))

/-- Recursive finite sum `∑_{i = 0}^{n - 1} f i`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_zero (f : Nat → Nat) : sumRange f 0 = 0 := rfl

theorem sumRange_succ (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = sumRange f n + f n := rfl

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        h n (Nat.lt_succ_self n)]

theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih, Nat.succ_mul]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih, Nat.mul_add]

theorem sumRange_mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    symm
    rw [sumRange_congr (fun j _ => sumRange_zero (fun i => f i j)), sumRange_const, Nat.mul_zero]
  | succ m ih =>
    rw [sumRange_succ, ih]
    have hstep : ∀ k : Nat,
        sumRange (fun j => sumRange (fun i => f i j) m) k + sumRange (fun j => f m j) k =
        sumRange (fun j => sumRange (fun i => f i j) (m + 1)) k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [sumRange_succ, sumRange_succ, sumRange_succ, sumRange_succ]
        omega
    exact hstep n

/-- Splitting `sumRange f (a + b)` at `a`. -/
theorem sumRange_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [Nat.add_succ, sumRange_succ, sumRange_succ, ih]
    omega

/-- Cyclic shift invariance: `∑_{m < b} f ((m + s) % b) = ∑_{i < b} f i` for `0 < b`. -/
theorem sumRange_shift_mod (f : Nat → Nat) {b : Nat} (hb : 0 < b) (s : Nat) :
    sumRange (fun m => f ((m + s) % b)) b = sumRange f b := by
  let r := s % b
  have hrb : r < b := Nat.mod_lt s hb
  have hmod : ∀ m, (m + s) % b = (m + r) % b := by
    intro m
    rw [Nat.add_mod, Nat.add_mod m r b, Nat.mod_mod]
  rw [sumRange_congr (fun m _ => congrArg f (hmod m))]
  have hsplit1 : b = (b - r) + r := by omega
  have hsplit2 : b = r + (b - r) := by omega
  have hpart1 : sumRange (fun m => f ((m + r) % b)) (b - r) =
      sumRange (fun m => f (r + m)) (b - r) := by
    apply sumRange_congr
    intro m hm
    have hlt : m + r < b := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have hpart2 : sumRange (fun j => f (((b - r) + j + r) % b)) r =
      sumRange f r := by
    apply sumRange_congr
    intro j hj
    have heq : (b - r) + j + r = b + j := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j < b)]
  calc sumRange (fun m => f ((m + r) % b)) b
      = sumRange (fun m => f ((m + r) % b)) ((b - r) + r) := congrArg _ hsplit1
    _ = sumRange (fun m => f ((m + r) % b)) (b - r) +
        sumRange (fun j => f (((b - r) + j + r) % b)) r := sumRange_split _ (b - r) r
    _ = sumRange (fun m => f (r + m)) (b - r) + sumRange f r := by rw [hpart1, hpart2]
    _ = sumRange f r + sumRange (fun m => f (r + m)) (b - r) := Nat.add_comm _ _
    _ = sumRange f (r + (b - r)) := (sumRange_split f r (b - r)).symm
    _ = sumRange f b := congrArg _ hsplit2.symm

/-! ### 1. V24 §7.11–7.12: Parameter Bounds, Lemma 7.1 & Corollary 7.2 -/

/-- V24 §7.12 Corollary 7.2 tangent-direction dimension bound:
    from `ν ≥ 1`, `dim_X = ν + h * p` (Lemma 7.1), and `dim_U + r * g = dim_X`
    (rank-nullity on `Φ : X → Hom(P, W/P)` with `ker Φ = ⊕ P_i` of dim `r * g`),
    the number of independent tangent directions `D_dir = (1 + h * p) - r * g`
    satisfies `D_dir ≤ dim_U`. -/
theorem cor72_dir_bound {ν h p r g dimX dimU : Nat}
    (hν : 1 ≤ ν) (hX : dimX = ν + h * p) (hU : dimU + r * g = dimX) :
    (1 + h * p) - r * g ≤ dimU := by
  omega

/-- Valid `(p, g)` bounds from V24 §7.11–7.12. -/
theorem thm74_valid_pg_bounds {c E d L p g : Nat}
    (heq : E = L + d)
    (_hp1 : 1 ≤ p) (hpc : p ≤ c) (hpE : p < E)
    (hg1 : 1 ≤ g) (hgL : p - L ≤ g) (hgd : g ≤ d) (hgp : g ≤ p) :
    0 < E - p ∧ p - g ≤ L ∧ g ≤ d ∧ g ≤ p ∧ 1 ≤ g ∧ p ≤ c := by
  omega

/-! ### 2. V24 §7.14: Cyclic-Shift Averaging Lemma -/

/-- **V24 §7.14 Averaging Lemma** (proved via cyclic `k`-windows, avoiding binomial coefficients):
    If `0 < b` and every cyclic `k`-window satisfies
    `z ≤ ∑_{j < k} w ((m + j) % b)`, then `b * z ≤ k * ∑_{i < b} w i`. -/
theorem avg_k_subset {b k z : Nat} (hb : 0 < b) (w : Nat → Nat)
    (hwin : ∀ m, m < b → z ≤ sumRange (fun j => w ((m + j) % b)) k) :
    b * z ≤ k * sumRange w b := by
  have h1 : sumRange (fun _ => z) b ≤
      sumRange (fun m => sumRange (fun j => w ((m + j) % b)) k) b :=
    sumRange_mono hwin
  rw [sumRange_const, sumRange_swap] at h1
  have h2 : sumRange (fun j => sumRange (fun m => w ((m + j) % b)) b) k =
      sumRange (fun _ => sumRange w b) k :=
    sumRange_congr (fun j _ => sumRange_shift_mod w hb j)
  rw [h2, sumRange_const] at h1
  exact h1

/-! ### 3. V24 §7.14: Lemma 6.76 Codimension Identity & Convexity Sum Bound -/

/-- **V24 Lemma 6.76 exact codimension identity**:
    When `H = d + u`, `g ≤ d`, `g ≤ t`, and `t - g < u`, the variable reduction
    `u * t - (t - g) * (u + g)` equals `g * ((H - t) + g - d)`. -/
theorem lem676_codim_eq {d u H t g : Nat}
    (hH : H = d + u) (hgd : g ≤ d) (hgt : g ≤ t) (htu : t - g < u) :
    u * t - (t - g) * (u + g) = g * ((H - t) + g - d) := by
  have h1 : (H - t) + g - d = u + g - t := by omega
  rw [h1]
  have h2 : t = (t - g) + g := by omega
  have h3 : (t - g) * (u + g) + g * (u + g - t) = u * t := by
    have h4 : (u + g - t) + t = u + g := by omega
    have h5 : (t - g) * (u + g) + g * (u + g - t) =
        (t - g) * u + (t - g) * g + g * (u + g - t) := by
      rw [Nat.mul_add]
    have h6 : g * (u + g - t) + g * t = g * (u + g) := by
      rw [← Nat.mul_add, h4]
    have h7 : g * (u + g) = g * u + g * g := Nat.mul_add g u g
    have h8 : (t - g) * g + g * g = t * g := by
      rw [← Nat.add_mul, ← h2]
    have h9 : (t - g) * u + g * u = t * u := by
      rw [← Nat.add_mul, ← h2]
    have h10 : t * u = u * t := Nat.mul_comm t u
    have h11 : g * t = t * g := Nat.mul_comm g t
    omega
  omega

/-- Pointwise saturating-subtraction lower bound: `sumRange f b` vs `sumRange (fun i => f i - c) b`. -/
theorem sumRange_sub_ge (f : Nat → Nat) (c n : Nat) :
    sumRange f n - n * c ≤ sumRange (fun i => f i - c) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, Nat.succ_mul]
    omega

/-- **V24 §7.14 Sum-of-Max Convexity Lower Bound**:
    If `b * z ≤ k * ∑_{i < b} (H - t i)`, then
    `b * g * (z - k * (d - g)) ≤ k * ∑_{i < b} g * ((H - t i) + g - d)`. -/
theorem sum_codim_lower {b k H d g z : Nat} (t : Nat → Nat)
    (havg : b * z ≤ k * sumRange (fun i => H - t i) b) :
    b * g * (z - k * (d - g)) ≤
      k * sumRange (fun i => g * ((H - t i) + g - d)) b := by
  rw [sumRange_mul_left]
  by_cases hdg : d ≤ g
  · have hdg0 : d - g = 0 := by omega
    rw [hdg0, Nat.mul_zero, Nat.sub_zero]
    have hmono : sumRange (fun i => H - t i) b ≤ sumRange (fun i => (H - t i) + g - d) b :=
      sumRange_mono (fun i _ => by omega)
    calc b * g * z
        = g * (b * z) := by rw [Nat.mul_comm b g, Nat.mul_assoc]
      _ ≤ g * (k * sumRange (fun i => H - t i) b) := Nat.mul_le_mul_left g havg
      _ ≤ g * (k * sumRange (fun i => (H - t i) + g - d) b) :=
          Nat.mul_le_mul_left g (Nat.mul_le_mul_left k hmono)
      _ = k * (g * sumRange (fun i => (H - t i) + g - d) b) :=
          Nat.mul_left_comm g k _
  · have hsub_eq : ∀ i, (H - t i) + g - d = (H - t i) - (d - g) := fun i => by omega
    rw [sumRange_congr (fun i _ => hsub_eq i)]
    have hge := sumRange_sub_ge (fun i => H - t i) (d - g) b
    have hkge : k * (sumRange (fun i => H - t i) b - b * (d - g)) ≤
        k * sumRange (fun i => (H - t i) - (d - g)) b :=
      Nat.mul_le_mul_left k hge
    rw [Nat.mul_sub_left_distrib] at hkge
    have hstep : b * (z - k * (d - g)) ≤
        k * sumRange (fun i => H - t i) b - k * (b * (d - g)) := by
      rw [Nat.mul_sub_left_distrib]
      have hcomm : b * (k * (d - g)) = k * (b * (d - g)) := Nat.mul_left_comm b k (d - g)
      rw [hcomm]
      exact Nat.sub_le_sub_right havg _
    have hcomb : b * (z - k * (d - g)) ≤ k * sumRange (fun i => (H - t i) - (d - g)) b :=
      Nat.le_trans hstep hkge
    calc b * g * (z - k * (d - g))
        = g * (b * (z - k * (d - g))) := by rw [Nat.mul_comm b g, Nat.mul_assoc]
      _ ≤ g * (k * sumRange (fun i => (H - t i) - (d - g)) b) :=
            Nat.mul_le_mul_left g hcomb
      _ = k * (g * sumRange (fun i => (H - t i) - (d - g)) b) :=
            Nat.mul_left_comm g k _

/-! ### 4. V24 §7.14 Master Dimension-Counting Contradiction -/

/-- **V24 §7.14 Master Dimension-Counting Contradiction**:
    Given `Thm74Inequality b c E r d L k` with `0 < b`, any valid `(p, g)`,
    and any subspace-intersection profile `t : Nat → Nat` (`t_i = dim(P ∩ T_i) ≤ H`)
    whose cyclic `k`-windows span `W/P` (dim `E - p`), the total eliminated variables
    `D_dir + ∑_{i < b} g * max(0, H - t_i + g - d)` STRICTLY EXCEED the `p * (E - p)`
    Grassmannian chart variables of `P`. -/
theorem thm74_dim_contradiction {b c E r d L k H p g : Nat}
    (hb : 0 < b)
    (hineq : Thm74Inequality b c E r d L k)
    (hp1 : 1 ≤ p) (hpc : p ≤ c) (hpE : p < E)
    (hg1 : 1 ≤ g) (hgL : p - L ≤ g) (hgd : g ≤ d) (hgp : g ≤ p)
    (t : Nat → Nat)
    (hwin : ∀ m, m < b → E - p ≤ sumRange (fun j => H - t ((m + j) % b)) k) :
    p * (E - p) <
      ((1 + (r - c) * p) - r * g) +
      sumRange (fun i => g * ((H - t i) + g - d)) b := by
  have h26 := hineq p g hp1 hpc hpE hg1 hgL hgd hgp
  have havg := avg_k_subset hb (fun i => H - t i) hwin
  have hsum := sum_codim_lower (d := d) (g := g) t havg
  have hmul : k * (p * (E - p)) <
      k * (((1 + (r - c) * p) - r * g) + sumRange (fun i => g * ((H - t i) + g - d)) b) := by
    rw [Nat.mul_add]
    exact Nat.lt_of_lt_of_le h26 (Nat.add_le_add_left hsum _)
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### 5. Minimal Decomposition of `Thm74Bridge` into 2 Algebraic-Geometry Sub-Lemmas -/

/-- Valid `(p, g)` range for V24 Theorem 7.4. -/
def ValidPG (c E d L p g : Nat) : Prop :=
  1 ≤ p ∧ p ≤ c ∧ p < E ∧ 1 ≤ g ∧ p - L ≤ g ∧ g ≤ d ∧ g ≤ p

/-- Abstract profile condition on `t_i = dim(P ∩ T_i)`: every cyclic `k`-window spans `W/P`. -/
def CyclicSpanProfile (b k H E p : Nat) (t : Nat → Nat) : Prop :=
  ∀ m, m < b → E - p ≤ sumRange (fun j => H - t ((m + j) % b)) k

/-- Strict variable excess for all valid `(p, g)` and all spanning profiles `t`. -/
def StrictVariableExcess (b c E r d L k H : Nat) : Prop :=
  ∀ p g : Nat, ValidPG c E d L p g →
  ∀ t : Nat → Nat, CyclicSpanProfile b k H E p t →
    p * (E - p) <
      ((1 + (r - c) * p) - r * g) +
      sumRange (fun i => g * ((H - t i) + g - d)) b

/-- **Unconditional Combinatorial Core of V24 Theorem 7.4**:
    `Thm74Inequality` implies `StrictVariableExcess` for EVERY valid `(p, g)` and
    EVERY spanning intersection profile `t`. -/
theorem strictVariableExcess_of_ineq {b c E r d L k H : Nat}
    (hb : 0 < b)
    (hineq : Thm74Inequality b c E r d L k) :
    StrictVariableExcess b c E r d L k H := by
  intro p g ⟨hp1, hpc, hpE, hg1, hgL, hgd, hgp⟩ t hwin
  exact thm74_dim_contradiction hb hineq hp1 hpc hpE hg1 hgL hgd hgp t hwin

/-- Clean reduction of any target `Goal : Prop` (e.g. `GridSpan a b c r`) to the
    two minimal algebraic-geometry bridges of V24 §7.12–7.14:
    - `hTransfer` (§7.12–7.13): if `¬Goal`, then there exist `(p, g)` with `ValidPG`
      and a spanning profile `t` realized by a `p`-plane `P` satisfying (27) for generic
      `W_i ⊂ T_i` and `D_dir` generic Plücker forms `λ_j`.
    - `hAvoid` (§7.14 Lemma 6.62 + Lemma 6.76): strict variable excess rules out such `(p, g, t)`. -/
theorem thm74_of_ag_bridges {b c E r d L k H : Nat} {Goal : Prop}
    {Realized : Nat → Nat → (Nat → Nat) → Prop}
    (hb : 0 < b)
    (hineq : Thm74Inequality b c E r d L k)
    (hTransfer : ¬ Goal → ∃ p g t, ValidPG c E d L p g ∧ CyclicSpanProfile b k H E p t ∧ Realized p g t)
    (hAvoid : ∀ p g t, ValidPG c E d L p g →
      p * (E - p) < ((1 + (r - c) * p) - r * g) + sumRange (fun i => g * ((H - t i) + g - d)) b →
      ¬ Realized p g t) :
    Goal := by
  by_cases hG : Goal
  · exact hG
  · exfalso
    obtain ⟨p, g, t, hpg, hprof, hreal⟩ := hTransfer hG
    have hexcess := strictVariableExcess_of_ineq hb hineq p g hpg t hprof
    exact hAvoid p g t hpg hexcess hreal

#print axioms cor72_dir_bound
#print axioms avg_k_subset
#print axioms lem676_codim_eq
#print axioms sum_codim_lower
#print axioms thm74_dim_contradiction
#print axioms strictVariableExcess_of_ineq
#print axioms thm74_of_ag_bridges

end RectangularH3.GeminiU2.Thm74Core
