import OrbitLanes28
import OrbitChunks28

/-! Weights on the first factor are i ↦ i mod n, with a ≤ n.  For each
pair (j,k), at most one value of i belongs to a chosen bucket.  We check
the proposed compact index of this row against its supplied inverse. -/
namespace RectangularH3.OrbitFixed28.Five
open Binary (checkRange checked)
open FastBinary (Tree word)
open Packed5 (pack)

structure Layout where
  B : Nat
  C : Nat
  ax : Nat
  ay : Nat
  az : Nat

structure Data where
  x : Nat
  y : Nat
  z : Nat
  u : Tree
  v : Tree
  w : Tree
  cols : Nat
  encoder : Nat
  decoder : Nat
  shortMask : Nat
  longMask : Nat

def read (code j : Nat) : Nat := (code >>> (16*j)) % 65536

def pick (code n j : Nat) : Nat := read code j % n

def rowI (l : Layout) (n h j k : Nat) : Nat :=
  (n - (pick l.B n j + pick l.C n k) % n + h) % n

def coeff (code anchor m s t i : Nat) : Nat :=
  if t < s then ((code >>> (3*(t*m+i))) % 8) % 5
  else if pick anchor m (t-s) = i then 1 else 0

theorem coeff_le (code anchor m s t i : Nat) :
    coeff code anchor m s t i ≤ 4 := by
  unfold coeff
  split
  · omega
  · split <;> decide

def lane (l : Layout) (d : Data) (a b c s i j k t : Nat) (g : Nat → Nat) : Nat :=
  let x := coeff d.x l.ax a s t i
  let y := coeff d.y l.ay b s t j
  let z := coeff d.z l.az c s t k
  y*z*g (word d.u a t i) + x*z*g (word d.v b t j) + x*y*g (word d.w c t k)

def total (l : Layout) (d : Data) (a b c s i j k : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => total l d a b c s i j k g t + lane l d a b c s i j k t g

def treeValid (T : Tree) (m r mask : Nat) : Bool :=
  checkRange (fun t => checkRange (fun i =>
     ((word T m t i &&& mask) == word T m t i)) m) r

def valid (d : Data) (a b c r : Nat) : Bool :=
  (((d.shortMask == pack 4096 d.cols (fun _ => 7)) &&
    (d.longMask == pack 4096 d.cols (fun _ => 511))) &&
    (treeValid d.u a r d.shortMask && treeValid d.v b r d.shortMask)) &&
    treeValid d.w c r d.shortMask

def row (l : Layout) (d : Data) (a b c s f n h j k : Nat) : Bool :=
  let i := rowI l n h j k
  if i < a then
    let t := read d.encoder (j+b*k)
    (decide (t < d.cols) && (read d.decoder t == j+b*k)) &&
      Lanes.ok (total l d a b c s i j k id (s+f)) t d.longMask
  else true

def rows (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  checkRange (fun k => checkRange (fun j => row l d a b c s f n h j k) b) c

def accepted (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  valid d a b c (s+f) && rows l d a b c s f n h

variable {l : Layout} {d : Data} {a b c s f r n h i j k t v : Nat}

theorem checked_word {T : Tree} {m mask : Nat}
    (hm : mask = pack 4096 d.cols (fun _ => 7))
    (hT : treeValid T m r mask = true) (ht : t < r) (hi : i < m) :
    word T m t i = pack 4096 d.cols (Lanes.digit (word T m t i)) ∧
      ∀ e, e < d.cols → Lanes.digit (word T m t i) e ≤ 7 := by
  have hw : word T m t i &&& mask = word T m t i :=
    eq_of_beq (checked (checked hT t ht) i hi)
  rw [hm] at hw
  exact Lanes.unpack (by decide : 7 < 4096) hw

def components (l : Layout) (d : Data) (a b c s i j k t : Nat) (e : Nat) : Nat :=
  total l d a b c s i j k (fun u => Lanes.digit u e) t

theorem totals
    (hc : valid d a b c r = true) (hi : i < a) (hj : j < b) (hk : k < c) (ht : t ≤ r) :
    total l d a b c s i j k id t =
      pack 4096 d.cols (components l d a b c s i j k t) ∧
    ∀ e, e < d.cols → components l d a b c s i j k t e ≤ t * 336 := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hm,_⟩,hu,hv⟩,hw⟩ := hc
  induction t with
  | zero => exact ⟨(Packed5.pack_const_zero 4096 d.cols).symm, fun _ _ => Nat.le_refl 0⟩
  | succ t ih =>
    obtain ⟨hp, hq⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨pu, qu⟩ := checked_word (d:=d) hm hu (Nat.lt_of_succ_le ht) hi
    obtain ⟨pv, qv⟩ := checked_word (d:=d) hm hv (Nat.lt_of_succ_le ht) hj
    obtain ⟨pw, qw⟩ := checked_word (d:=d) hm hw (Nat.lt_of_succ_le ht) hk
    constructor
    · unfold components at *
      simp only [total, lane, id_eq, Packed5.pack_add, Packed5.pack_mul]
      rw [hp, ← pu, ← pv, ← pw]
    · intro e he
      have bx := coeff_le d.x l.ax a s t i
      have by₀ := coeff_le d.y l.ay b s t j
      have bz := coeff_le d.z l.az c s t k
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul by₀ bz) (qu e he)
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul bx bz) (qv e he)
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul bx by₀) (qw e he)
      have h4 := hq e he
      unfold components at h4 ⊢
      simp only [total, lane]
      omega

theorem at_row
    (hc : accepted l d a b c s f n h = true) (hr : s+f ≤ 12)
    (hi : i < a) (hj : j < b) (hk : k < c) (he : rowI l n h j k = i) :
    let u := read d.encoder (j+b*k)
    u < d.cols ∧ read d.decoder u = j+b*k ∧
    ∀ e, e < d.cols →
      components l d a b c s i j k (s+f) e % 5 = if u = e then 1 else 0 := by
  rw [accepted, Bool.and_eq_true] at hc
  have hh : row l d a b c s f n h j k = true :=
    checked (checked hc.2 k hk) j hj
  simp only [row, he, if_pos hi, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨hu,hv⟩,hw⟩ := hh
  refine ⟨hu,hv,?_⟩
  have hp := hc.1
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hp
  rw [hp.1.1.2] at hw
  obtain ⟨h1,h2⟩ := totals (l:=l) (s:=s) hc.1 hi hj hk (Nat.le_refl _)
  exact Lanes.checked hu h1 (fun e he => by have := h2 e he; omega) hw

#print axioms totals
#print axioms at_row
end RectangularH3.OrbitFixed28.Five
