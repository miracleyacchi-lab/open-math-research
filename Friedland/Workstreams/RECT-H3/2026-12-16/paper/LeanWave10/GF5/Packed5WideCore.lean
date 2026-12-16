import Packed5Core

/-! Carry-free Naturals: the full product row is checked by one
integer equality. Each potential digit is bounded below the radix. -/
namespace RectangularH3.Packed5

def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * pack base n (fun j => f (j+1))

def dotWide (A W : Tree) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => dotWide A W i k + entry A i k * W.at k

def quotient (T : Tree) (i j : Nat) : Nat := (T.at i >>> (13*j)) % 8192

def checkWideInput (B W : Tree) (_k n start len : Nat) : Bool :=
  verifyRange (fun row => W.at (start+row) == pack 8192 n (entry B (start+row))) len

def checkWideRow (A W C T : Tree) (k n i : Nat) : Bool :=
  dotWide A W i k == pack 8192 n (fun j => entry C i j + 5 * quotient T i j) &&
  verifyRange (fun j => entry C i j + 5 * quotient T i j < 8192) n

theorem checkedWideInput {B W : Tree} {k n start len i : Nat}
    (h : checkWideInput B W k n start len = true) (h₀ : start ≤ i) (h₁ : i < start+len) :
    W.at i = pack 8192 n (entry B i) := by
  have h' := verifyRange_at
    (P := fun q => W.at (start+q) == pack 8192 n (entry B (start+q))) h
    (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at h'
  exact eq_of_beq h'

theorem pack_add (base n : Nat) (f g : Nat → Nat) :
    pack base n (fun j => f j + g j) = pack base n f + pack base n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,ih,Nat.mul_add]
    omega

theorem pack_mul (base n s : Nat) (f : Nat → Nat) :
    pack base n (fun j => s * f j) = s * pack base n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,ih,Nat.mul_add]
    congr 1
    rw [Nat.mul_left_comm]

theorem pack_const_zero (base n : Nat) : pack base n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack,ih]

theorem dotWide_pack {A B W : Tree} {i k n : Nat}
    (h : ∀ t, t < k → W.at t = pack 8192 n (entry B t)) :
    dotWide A W i k = pack 8192 n (fun j => dots A B i j k) := by
  induction k with
  | zero => simp [dotWide,dots,pack_const_zero]
  | succ k ih =>
    unfold dotWide
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]
    simp only [dots, pack_add, pack_mul]

theorem dots_bound (A B : Tree) (i j k : Nat) : dots A B i j k ≤ k*49 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h₁ : entry A i k ≤ 7 := by unfold entry; omega
    have h₂ : entry B k j ≤ 7 := by unfold entry; omega
    have hh := Nat.mul_le_mul h₁ h₂
    rw [dots]
    omega

theorem pack_inj_bounded {base n : Nat} (hb : 0 < base) {f g : Nat → Nat}
    (hf : ∀ j, j < n → f j < base) (hg : ∀ j, j < n → g j < base)
    (h : pack base n f = pack base n g) :
    ∀ j, j < n → f j = g j := by
  induction n generalizing f g with
  | zero => intro j hj; omega
  | succ n ih =>
    have h₀f := hf 0 (Nat.zero_lt_succ n)
    have h₀g := hg 0 (Nat.zero_lt_succ n)
    rw [pack,pack] at h
    have he := congrArg (· % base) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀f, Nat.mod_eq_of_lt h₀g] at he
    have hh := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel (he ▸ h))
    intro j hj
    cases j with
    | zero => exact he
    | succ j =>
      exact ih (fun i hi => hf (i+1) (Nat.succ_lt_succ hi))
          (fun i hi => hg (i+1) (Nat.succ_lt_succ hi)) hh j (Nat.lt_of_succ_lt_succ hj)

theorem checkedWide {A B W C T : Tree} {k n i j : Nat}
    (hk : k*49 < 8192)
    (hW : ∀ t, t < k → W.at t = pack 8192 n (entry B t))
    (h : checkWideRow A W C T k n i = true) (hj : j < n) :
    dots A B i j k % 5 = entry C i j % 5 := by
  rw [checkWideRow, Bool.and_eq_true] at h
  have he := eq_of_beq h.1
  rw [dotWide_pack hW] at he
  have hd := pack_inj_bounded (by decide : 0 < 8192)
    (fun j _ => Nat.lt_of_le_of_lt (dots_bound A B i j k) hk)
    (fun j hj => of_decide_eq_true (verifyRange_at
      (P := fun j => decide (entry C i j + 5 * quotient T i j < 8192)) h.2 hj)) he j hj
  rw [hd, Nat.add_mul_mod_self_left]

def checkWideBlock (A W C T : Tree) (k n start len : Nat) : Bool :=
  verifyRange (fun q => checkWideRow A W C T k n (start+q)) len

theorem checkedWideBlock {A W C T : Tree} {k n start len i : Nat}
    (h : checkWideBlock A W C T k n start len = true)
    (h₀ : start ≤ i) (h₁ : i < start+len) :
    checkWideRow A W C T k n i = true := by
  have hh := verifyRange_at (P := fun q => checkWideRow A W C T k n (start+q)) h
    (i := i-start) (by omega)
  rwa [Nat.add_sub_of_le h₀] at hh

def checkDeltaRow (I : Tree) (n i : Nat) : Bool :=
  verifyRange (fun j => entry I i j == if i = j then 1 else 0) n

def checkDeltaBlock (I : Tree) (n start count : Nat) : Bool :=
  verifyRange (fun q => checkDeltaRow I n (start+q)) count

theorem checkedDelta {I : Tree} {n start count i j : Nat}
    (h : checkDeltaBlock I n start count = true) (h₀ : start ≤ i) (h₁ : i < start+count)
    (hj : j < n) : entry I i j = if i = j then 1 else 0 := by
  have h' := verifyRange_at (P := fun q => checkDeltaRow I n (start+q)) h
    (i := i-start) (by omega)
  rw [Nat.add_sub_of_le h₀] at h'
  exact eq_of_beq (verifyRange_at (P := fun j => entry I i j == if i = j then 1 else 0) h' hj)

end RectangularH3.Packed5
