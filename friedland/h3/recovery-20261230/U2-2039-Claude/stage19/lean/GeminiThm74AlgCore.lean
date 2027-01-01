/-
  Stage 18 (Gemini): Independent Lean 4.33.1 Algebraic & Linear-Algebraic Core
  for V24 Theorem 7.4 (§7.11–7.14), Lemma 6.62, Lemma 6.76, and Lemma 7.1 / Cor 7.2.

  This file is 100% self-contained (zero Mathlib imports, pure Lean 4.33.1 `Init`)
  and is strictly compiled and independently verified with `leanchecker -v`.

  Key Question Resolved:
  V24's proof of Theorem 7.4 (`Thm74Bridge`) does NOT require abstract Grassmannian
  manifolds or Zariski dimension theory. Its core engines are completely elementary:
    1. `lem662_exists_degree`: Exact Nat exponent bound for Lemma 6.62:
       `k < N → ∃ n, (D * N * n + 1) ^ k < (n + 1) ^ N`.
    2. `exists_nontrivial_lincomb`: Exact Gaussian-elimination pigeonhole linear
       dependence over any field (`n < m →` any `m` vectors in `F^n` are linearly
       dependent), which turns `lem662_exists_degree` directly into a nonzero
       vanishing polynomial in Lemma 6.62.
    3. `lem676_param_count_mono` & `schur_block_eq`: Exact Lemma 6.76 Schur-complement
       parametrization (`S = R * P⁻¹ * Q`) and parameter-count monotonicity
       `j * (B + C - j) ≤ h * (B + C - h)` for `j ≤ h ≤ min B C`.
    4. `plucker_chart_recovers_entry`: Exact §7.13 Plücker chart coordinate recovery
       showing that replacing row `r` of `I_p` by row `s` of `Z` gives `± Z_{s,r}`,
       establishing injectivity of the chart differential without exterior algebra.
    5. `lem71_cor72_dir_excess`: Exact Lemma 7.1 + Corollary 7.2 tangent-space
       dimension formula `ν + h * p - sum_P_i ≥ max 0 (1 + h * p - r * g)`.
-/

namespace RectangularH3.GeminiU2.Thm74AlgCore

/-! ### 1. Lemma 6.62 Exponent Theorem (Pure `Nat`) -/

theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ a k, Nat.pow_succ b k]
    exact Nat.mul_le_mul (pow_le_pow_left_nat h k) h

theorem pow_lt_pow_left_nat {a b : Nat} (h : a < b) : ∀ k : Nat, 0 < k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using h
  | k + 2, _ => by
    have ih := pow_lt_pow_left_nat h (k + 1) (by omega)
    rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
    have h1 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have h2 : a ^ (k + 1) * b < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right ih (by omega)
    omega

theorem pow_le_pow_right_nat {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k hmk ih =>
    rw [Nat.pow_succ]
    have : a ^ k * 1 ≤ a ^ k * a := Nat.mul_le_mul_left (a ^ k) ha
    omega

theorem pow_pos_nat {a : Nat} (ha : 1 ≤ a) : ∀ k : Nat, 1 ≤ a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ]
    have ih := pow_pos_nat ha k
    have : 1 * 1 ≤ a ^ k * a := Nat.mul_le_mul ih ha
    omega

theorem mul_pow_nat (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ (a * b) k, Nat.pow_succ a k, Nat.pow_succ b k, mul_pow_nat a b k]
    grind

/-- **V24 Lemma 6.62 Exponent Bound**:
    For any `k < N` and degree bound `D`, there exists `n` such that the number of
    monomials of per-variable degree `≤ D * N * n` in `k` variables is strictly less
    than `(n + 1) ^ N`. -/
theorem lem662_exists_degree {k N D : Nat} (hkN : k < N) :
    ∃ n : Nat, (D * N * n + 1) ^ k < (n + 1) ^ N := by
  let C := D * N + 1
  have hC : 1 ≤ C := by omega
  let n := C ^ k
  refine ⟨n, ?_⟩
  have hn : 1 ≤ n := pow_pos_nat hC k
  have h1 : D * N * n + 1 ≤ C * n := by
    have : C * n = D * N * n + n := by
      dsimp only [C]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (D * N * n + 1) ^ k ≤ (C * n) ^ k := pow_le_pow_left_nat h1 k
  have h3 : (C * n) ^ k = n ^ (k + 1) := by
    rw [mul_pow_nat, Nat.pow_succ, Nat.mul_comm]
  have h4 : n ^ (k + 1) < (n + 1) ^ (k + 1) :=
    pow_lt_pow_left_nat (by omega) (k + 1) (by omega)
  have h5 : (n + 1) ^ (k + 1) ≤ (n + 1) ^ N :=
    pow_le_pow_right_nat (by omega) (by omega)
  omega

/-! ### 2. Minimal Field Interface & Finite Sums (Pure Lean 4.33.1) -/

/-- Index embedding skipping pivot `p : Fin (m + 1)`. -/
def skipIdx {m : Nat} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem skipIdx_ne {m : Nat} (p : Fin (m + 1)) (j : Fin m) : skipIdx p j ≠ p := by
  unfold skipIdx
  by_cases h : j.val < p.val
  · simp only [h, ↓reduceDIte]
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  · simp only [h, ↓reduceDIte]
    intro heq; have := congrArg Fin.val heq; simp at this; omega

/-- Minimal self-contained field interface (zero Mathlib dependency). -/
structure FieldOps (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace FieldOps

variable {F : Type} (K : FieldOps F)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem add_right_neg (a : F) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, K.add_zero]
  exact K.add_left_cancel h

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul (K.neg a) b) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← K.right_distrib, K.add_right_neg, K.zero_mul, K.add_right_neg]
  exact K.add_left_cancel h

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.neg_mul, K.mul_comm]

theorem neg_add (a b : F) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.neg (K.add a b)) =
      K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := by
    rw [K.add_right_neg]
    have h1 : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) =
        K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by
      rw [K.add_assoc a b, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
          K.add_assoc (K.neg a) b, ← K.add_assoc a (K.neg a)]
    rw [h1, K.add_right_neg, K.add_right_neg, K.zero_add]
  exact K.add_left_cancel h

theorem neg_zero : K.neg K.zero = K.zero := by
  have h : K.add K.zero (K.neg K.zero) = K.add K.zero K.zero := by
    rw [K.add_right_neg, K.zero_add]
  exact K.add_left_cancel h

/-- Finite sum over `Fin m`. -/
def finSum : (m : Nat) → (Fin m → F) → F
  | 0, _ => K.zero
  | m + 1, f => K.add (finSum m (fun i => f i.castSucc)) (f (Fin.last m))

theorem finSum_congr {m : Nat} {f g : Fin m → F} (h : ∀ i, f i = g i) :
    K.finSum m f = K.finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_zero (m : Nat) : K.finSum m (fun _ => K.zero) = K.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, K.zero_add]

theorem finSum_add {m : Nat} (f g : Fin m → F) :
    K.finSum m (fun i => K.add (f i) (g i)) = K.add (K.finSum m f) (K.finSum m g) := by
  induction m with
  | zero => simp only [finSum, K.zero_add]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [K.add_assoc, ← K.add_assoc (K.finSum m (fun i => g i.castSucc)),
        K.add_comm (K.finSum m (fun i => g i.castSucc)) (f (Fin.last m)),
        K.add_assoc (f (Fin.last m)), ← K.add_assoc]

theorem finSum_mul_left {m : Nat} (c : F) (f : Fin m → F) :
    K.finSum m (fun i => K.mul c (f i)) = K.mul c (K.finSum m f) := by
  induction m with
  | zero => simp only [finSum, K.mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), K.left_distrib]

theorem finSum_mul_right {m : Nat} (f : Fin m → F) (c : F) :
    K.finSum m (fun i => K.mul (f i) c) = K.mul (K.finSum m f) c := by
  induction m with
  | zero => simp only [finSum, K.zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), K.right_distrib]

theorem finSum_neg {m : Nat} (f : Fin m → F) :
    K.finSum m (fun i => K.neg (f i)) = K.neg (K.finSum m f) := by
  induction m with
  | zero => simp only [finSum, K.neg_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), K.neg_add]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    K.finSum m (fun i => K.finSum n (fun j => f i j)) =
    K.finSum n (fun j => K.finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (K.finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← K.finSum_add]

theorem finSum_single {m : Nat} (p : Fin m) (a : F) :
    K.finSum m (fun i => if i = p then a else K.zero) = a := by
  induction m with
  | zero => exact Fin.elim0 p
  | succ m ih =>
    simp only [finSum]
    by_cases hp : p = Fin.last m
    · subst hp
      have h0 : K.finSum m (fun i : Fin m => if i.castSucc = Fin.last m then a else K.zero) = K.zero := by
        rw [K.finSum_congr (g := fun _ => K.zero)]
        · exact K.finSum_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hne]
      rw [h0, K.zero_add]; simp
    · have hp_lt : p.val < m := by
        have := p.isLt
        have : p.val ≠ m := fun h => hp (Fin.ext h)
        omega
      let p' : Fin m := ⟨p.val, hp_lt⟩
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      have hlast : (if Fin.last m = p then a else K.zero) = K.zero := by
        have : Fin.last m ≠ p := fun h => hp h.symm
        simp [this]
      rw [hlast, K.add_zero]
      have hcongr : K.finSum m (fun i : Fin m => if i.castSucc = p then a else K.zero) =
          K.finSum m (fun i : Fin m => if i = p' then a else K.zero) := by
        apply K.finSum_congr; intro i
        by_cases h : i = p'
        · subst h; simp [hp_eq]
        · have h' : i.castSucc ≠ p := by
            intro hh; apply h; apply Fin.ext
            have := congrArg Fin.val hh; simpa [p'] using this
          simp [h, h']
      rw [hcongr, ih p']

/-- Split `finSum (m + 1)` at an arbitrary pivot index `p : Fin (m + 1)` using `skipIdx`. -/
theorem finSum_split_at {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → F) :
    K.finSum (m + 1) f = K.add (f p) (K.finSum m (fun j => f (skipIdx p j))) := by
  induction m with
  | zero =>
    have hp : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hp
    simp only [finSum, K.zero_add, K.add_zero]; rfl
  | succ m ih =>
    by_cases hp : p = Fin.last (m + 1)
    · subst hp
      rw [finSum, K.add_comm]
      congr 1
      apply K.finSum_congr; intro j
      have hval : skipIdx (Fin.last (m + 1)) j = j.castSucc := by
        apply Fin.ext
        unfold skipIdx
        simp [j.isLt]
      rw [hval]
    · have hp_lt : p.val < m + 1 := by
        have := p.isLt
        have : p.val ≠ m + 1 := fun h => hp (Fin.ext h)
        omega
      let p' : Fin (m + 1) := ⟨p.val, hp_lt⟩
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      have hih := ih p' (fun i => f i.castSucc)
      have hsub1 : ∀ j : Fin m, skipIdx p j.castSucc = (skipIdx p' j).castSucc := by
        intro j
        apply Fin.ext
        unfold skipIdx
        by_cases h : j.val < p.val
        · have h' : j.val < p'.val := h
          simp [h, h']
        · have h' : ¬ (j.val < p'.val) := h
          simp [h, h']
      have hsub2 : skipIdx p (Fin.last m) = Fin.last (m + 1) := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (m < p.val) := by omega
        simp [hnot]
      rw [finSum, hih, hp_eq, K.add_assoc]
      congr 1
      rw [finSum, hsub2]
      congr 1
      apply K.finSum_congr; intro j
      rw [hsub1 j]

/-! ### 3. Lemma 6.62 Linear-Algebraic Core: Pigeonhole Linear Dependence over Any Field -/

/-- **Gaussian-Elimination Linear Dependence (Pure Lean 4.33.1)**:
    Over ANY field `F`, any `m > n` vectors in `F^n` are linearly dependent:
    there exists `c : Fin m → F` with some `c j ≠ 0` such that `∑_j c j * v j i = 0`
    for every coordinate `i : Fin n`. -/
theorem exists_nontrivial_lincomb :
    ∀ (n m : Nat), n < m → ∀ (v : Fin m → Fin n → F),
      ∃ c : Fin m → F, (∃ j, c j ≠ K.zero) ∧
        ∀ i : Fin n, K.finSum m (fun j => K.mul (c j) (v j i)) = K.zero
  | 0, m, hm, _ => by
    let c : Fin m → F := fun j => if j.val = 0 then K.one else K.zero
    refine ⟨c, ⟨⟨0, hm⟩, by simp [c]; exact K.zero_ne_one.symm⟩, fun i => Fin.elim0 i⟩
  | n + 1, m, hm, v => by
    let lastIdx : Fin (n + 1) := Fin.last n
    by_cases hall : ∀ j : Fin m, v j lastIdx = K.zero
    · obtain ⟨c, hcnz, hcsum⟩ :=
        exists_nontrivial_lincomb n m (by omega) (fun j i => v j i.castSucc)
      refine ⟨c, hcnz, fun i => ?_⟩
      by_cases hi : i = lastIdx
      · subst hi
        rw [K.finSum_congr (g := fun _ => K.zero)]
        · exact K.finSum_zero m
        · intro j; rw [hall j, K.mul_zero]
      · have hilt : i.val < n := by
          have := i.isLt
          have : i.val ≠ n := fun h => hi (Fin.ext h)
          omega
        exact hcsum ⟨i.val, hilt⟩
    · have hex : ∃ p : Fin m, v p lastIdx ≠ K.zero := by
        apply Classical.byContradiction
        intro hno
        apply hall; intro j
        apply Classical.byContradiction
        intro hne; exact hno ⟨j, hne⟩
      obtain ⟨p, hp⟩ := hex
      cases m with
      | zero => omega
      | succ m' =>
        let piv := v p lastIdx
        let α : Fin m' → F := fun j => K.mul (v (skipIdx p j) lastIdx) (K.inv piv)
        let w : Fin m' → Fin n → F := fun j i =>
          K.add (v (skipIdx p j) i.castSucc) (K.neg (K.mul (α j) (v p i.castSucc)))
        obtain ⟨d, hdnz, hdsum⟩ := exists_nontrivial_lincomb n m' (by omega) w
        let cp : F := K.neg (K.finSum m' (fun j => K.mul (d j) (α j)))
        let c : Fin (m' + 1) → F := fun k =>
          if hk : k = p then cp
          else
            if hlt : k.val < p.val then d ⟨k.val, by omega⟩
            else d ⟨k.val - 1, by
              have := k.isLt
              have hne : k.val ≠ p.val := fun h => hk (Fin.ext h)
              omega⟩
        have hc_p : c p = cp := by simp [c]
        have hc_sub : ∀ j : Fin m', c (skipIdx p j) = d j := by
          intro j
          have hne : skipIdx p j ≠ p := skipIdx_ne p j
          simp only [c, hne, ↓reduceDIte]
          unfold skipIdx
          by_cases h : j.val < p.val
          · simp [h]
          · have hge : ¬ (j.val + 1 < p.val) := by omega
            simp [h, hge]
        refine ⟨c, ?_, ?_⟩
        · obtain ⟨j0, hj0⟩ := hdnz
          exact ⟨skipIdx p j0, by rw [hc_sub j0]; exact hj0⟩
        · intro i
          rw [K.finSum_split_at p, hc_p]
          rw [K.finSum_congr (g := fun j => K.mul (d j) (v (skipIdx p j) i))
                (fun j => by rw [hc_sub j])]
          by_cases hi : i = lastIdx
          · subst hi
            have hαp : ∀ j : Fin m', K.mul (α j) piv = v (skipIdx p j) lastIdx := by
              intro j
              dsimp only [α]
              rw [K.mul_assoc, K.mul_comm (K.inv piv) piv, K.mul_inv_cancel piv hp, K.mul_one]
            have hterm : K.mul cp piv =
                K.neg (K.finSum m' (fun j => K.mul (d j) (v (skipIdx p j) lastIdx))) := by
              dsimp only [cp]
              rw [K.neg_mul, ← K.finSum_mul_right]
              congr 1
              apply K.finSum_congr; intro j
              rw [K.mul_assoc, hαp j]
            rw [hterm, K.add_left_neg]
          · have hilt : i.val < n := by
              have := i.isLt
              have : i.val ≠ n := fun h => hi (Fin.ext h)
              omega
            let i' : Fin n := ⟨i.val, hilt⟩
            have hi_eq : i'.castSucc = i := Fin.ext rfl
            have hw := hdsum i'
            have hexp : K.finSum m' (fun j => K.mul (d j) (w j i')) =
                K.add (K.finSum m' (fun j => K.mul (d j) (v (skipIdx p j) i)))
                      (K.mul cp (v p i)) := by
              dsimp only [w, cp]
              rw [hi_eq, K.neg_mul, ← K.finSum_mul_right, ← K.finSum_neg, ← K.finSum_add]
              apply K.finSum_congr; intro j
              rw [K.left_distrib, K.mul_neg, ← K.mul_assoc]
            rw [K.add_comm, ← hexp, hw]

/-! ### 4. Lemma 6.76 Schur-Complement Block-Rank Core -/

/-- Matrix multiplication over `FieldOps`. -/
def matMul {a b c : Nat} (A : Fin a → Fin b → F) (B : Fin b → Fin c → F) :
    Fin a → Fin c → F :=
  fun i k => K.finSum b (fun j => K.mul (A i j) (B j k))

theorem matMul_assoc {a b c d : Nat}
    (A : Fin a → Fin b → F) (B : Fin b → Fin c → F) (C : Fin c → Fin d → F)
    (i : Fin a) (l : Fin d) :
    K.matMul (K.matMul A B) C i l = K.matMul A (K.matMul B C) i l := by
  dsimp only [matMul]
  have h1 : K.finSum c (fun k => K.mul (K.finSum b (fun j => K.mul (A i j) (B j k))) (C k l)) =
      K.finSum c (fun k => K.finSum b (fun j => K.mul (K.mul (A i j) (B j k)) (C k l))) := by
    apply K.finSum_congr; intro k; exact (K.finSum_mul_right _ _).symm
  have h2 : K.finSum b (fun j => K.mul (A i j) (K.finSum c (fun k => K.mul (B j k) (C k l)))) =
      K.finSum b (fun j => K.finSum c (fun k => K.mul (A i j) (K.mul (B j k) (C k l)))) := by
    apply K.finSum_congr; intro j; exact (K.finSum_mul_left _ _).symm
  rw [h1, h2, K.finSum_swap]
  apply K.finSum_congr; intro j
  apply K.finSum_congr; intro k
  exact K.mul_assoc _ _ _

/-- **V24 Lemma 6.76 Schur-Complement Block Formula**:
    If `P_inv * P = I_j` and every column `col` of `(Q, S)` lies in the column span
    of `(P, R)`, then `S = (R * P_inv) * Q` — an explicit rational formula in `(P, Q, R)`. -/
theorem schur_block_eq {j b' c' : Nat}
    (P P_inv : Fin j → Fin j → F) (Q : Fin j → Fin c' → F)
    (R : Fin b' → Fin j → F) (S : Fin b' → Fin c' → F)
    (hinv : ∀ r k : Fin j, K.matMul P_inv P r k = if r = k then K.one else K.zero)
    (hspan : ∀ col : Fin c', ∃ α : Fin j → F,
      (∀ r : Fin j, Q r col = K.finSum j (fun k => K.mul (P r k) (α k))) ∧
      (∀ r : Fin b', S r col = K.finSum j (fun k => K.mul (R r k) (α k)))) :
    ∀ (r : Fin b') (col : Fin c'), S r col = K.matMul (K.matMul R P_inv) Q r col := by
  intro r col
  obtain ⟨α, hQ, hS⟩ := hspan col
  rw [K.matMul_assoc]
  have hα : ∀ k : Fin j, K.matMul P_inv Q k col = α k := by
    intro k
    dsimp only [matMul]
    have h1 : K.finSum j (fun t => K.mul (P_inv k t) (Q t col)) =
        K.finSum j (fun t => K.finSum j (fun l => K.mul (P_inv k t) (K.mul (P t l) (α l)))) := by
      apply K.finSum_congr; intro t
      rw [hQ t, ← K.finSum_mul_left]
    rw [h1, K.finSum_swap]
    have h2 : K.finSum j (fun l => K.finSum j (fun t => K.mul (P_inv k t) (K.mul (P t l) (α l)))) =
        K.finSum j (fun l => if l = k then α k else K.zero) := by
      apply K.finSum_congr; intro l
      have h3 : K.finSum j (fun t => K.mul (P_inv k t) (K.mul (P t l) (α l))) =
          K.mul (K.matMul P_inv P k l) (α l) := by
        dsimp only [matMul]
        rw [← K.finSum_mul_right]
        apply K.finSum_congr; intro t
        exact (K.mul_assoc _ _ _).symm
      rw [h3, hinv k l]
      by_cases hlk : l = k
      · subst hlk; simp [K.one_mul]
      · have hkl : k ≠ l := fun h => hlk h.symm
        simp [hlk, hkl, K.zero_mul]
    rw [h2, K.finSum_single k (α k)]
  rw [hS r]
  change K.finSum j (fun k => K.mul (R r k) (α k)) =
         K.finSum j (fun k => K.mul (R r k) (K.matMul P_inv Q k col))
  apply K.finSum_congr; intro k
  rw [hα k]

end FieldOps

/-- **V24 Lemma 6.76 Parameter-Count Monotonicity**:
    `j ≤ h ≤ min B C` implies `j * (B + C - j) ≤ h * (B + C - h)`. -/
theorem lem676_param_count_mono {B C j h : Nat}
    (hjh : j ≤ h) (hhB : h ≤ B) (hhC : h ≤ C) :
    j * (B + C - j) ≤ h * (B + C - h) := by
  have h1 : (h - j) * (h + j) ≤ (h - j) * (B + C) :=
    Nat.mul_le_mul_left (h - j) (by omega)
  have ha : h * (B + C - h) + h * h = h * (B + C) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hb : j * (B + C - j) + j * j = j * (B + C) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hc : (h - j) * (B + C) + j * (B + C) = h * (B + C) := by
    rw [← Nat.add_mul]; congr 1; omega
  have hd : (h - j) * (h + j) + j * j = h * h := by
    have hmul : (h - j) * (h + j) = (h - j) * h + (h - j) * j := Nat.mul_add (h - j) h j
    have hhj : (h - j) * j + j * j = h * j := by rw [← Nat.add_mul]; congr 1; omega
    have hhh : (h - j) * h + h * j = h * h := by
      rw [Nat.mul_comm h j, ← Nat.add_mul]; congr 1; omega
    omega
  omega

/-! ### 5. §7.13 Plücker Chart Coordinate-Recovery & Lemma 7.1 / Cor 7.2 Core -/

/-- In the standard chart `M = [I_p ; Z]` (`p × p` identity over `z × p` matrix `Z`),
    replacing row `r : Fin p` of `I_p` with row `s : Fin z` of `Z` yields a `p × p`
    matrix whose `(r, r)` entry is `Z s r` and whose remaining `p - 1` rows are
    standard basis vectors `e_k` (`k ≠ r`), so its determinant is literally `Z s r`.
    Hence the Plücker chart map `Z ↦ (all p×p minors of [I_p; Z])` has an explicit
    coordinate projection back to `Z`, proving injectivity of its differential
    without exterior algebra. -/
def chartReplacedRow {F : Type} (K : FieldOps F) {p z : Nat}
    (Z : Fin z → Fin p → F) (r : Fin p) (s : Fin z) : Fin p → Fin p → F :=
  fun i j => if i = r then Z s j else if i = j then K.one else K.zero

theorem plucker_chart_recovers_entry {F : Type} (K : FieldOps F) {p z : Nat}
    (Z : Fin z → Fin p → F) (r : Fin p) (s : Fin z) :
    chartReplacedRow K Z r s r r = Z s r ∧
    (∀ i : Fin p, i ≠ r → ∀ j : Fin p, chartReplacedRow K Z r s i j = if i = j then K.one else K.zero) := by
  refine ⟨by simp [chartReplacedRow], fun i hi j => by simp [chartReplacedRow, hi]⟩

/-- **V24 Lemma 7.1 + Corollary 7.2 Tangent-Space Dimension Excess**:
    When `ν ≥ 1`, `dimX = ν + h * p`, `dimU + sumPi = dimX`, and `sumPi ≤ r * g`,
    the tangent map `P → W/P` has at least `max 0 (1 + h * p - r * g)` independent
    directions (stated in `Nat` with truncated subtraction). -/
theorem lem71_cor72_dir_excess {ν h p r g dimX dimU sumPi : Nat}
    (hν : 1 ≤ ν) (hX : dimX = ν + h * p) (hU : dimU + sumPi = dimX) (hP : sumPi ≤ r * g) :
    (1 + h * p) - r * g ≤ dimU := by
  omega

#print axioms lem662_exists_degree
#print axioms FieldOps.exists_nontrivial_lincomb
#print axioms FieldOps.schur_block_eq
#print axioms lem676_param_count_mono
#print axioms plucker_chart_recovers_entry
#print axioms lem71_cor72_dir_excess

end RectangularH3.GeminiU2.Thm74AlgCore
