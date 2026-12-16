import OrbitFiveCore28

/-! Reduce the pair coefficients modulo five before multiplying the
packed inverse words. Every redLane digit is then at most 84 per prototype
or anchor, so 48 labels fit without carries. A failing quotient-mask
check is still rejection: this theorem is a soundness bound, not a
claim that arbitrary digit choices pass the test. -/
namespace RectangularH3.OrbitFixed28.Five
open Binary (checkRange checked)
open FastBinary (Tree word)
open Packed5 (pack)

def redLane (l : Layout) (d : Data) (a b c s i j k t : Nat) (g : Nat → Nat) : Nat :=
  let x := coeff d.x l.ax a s t i
  let y := coeff d.y l.ay b s t j
  let z := coeff d.z l.az c s t k
  (y*z % 5)*g (word d.u a t i) + (x*z % 5)*g (word d.v b t j) + (x*y % 5)*g (word d.w c t k)

def redTotal (l : Layout) (d : Data) (a b c s i j k : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => redTotal l d a b c s i j k g t + redLane l d a b c s i j k t g

def redRow (l : Layout) (d : Data) (a b c s f n h j k : Nat) : Bool :=
  let i := rowI l n h j k
  if i < a then
    let t := read d.encoder (j+b*k)
    (decide (t < d.cols) && (read d.decoder t == j+b*k)) &&
      Lanes.ok (redTotal l d a b c s i j k id (s+f)) t d.longMask
  else true

def redRows (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  checkRange (fun k => checkRange (fun j => redRow l d a b c s f n h j k) b) c

def redAccepted (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  valid d a b c (s+f) && redRows l d a b c s f n h

variable {l : Layout} {d : Data} {a b c s f r n h i j k t v : Nat}

def redComponents (l : Layout) (d : Data) (a b c s i j k t : Nat) (e : Nat) : Nat :=
  redTotal l d a b c s i j k (fun u => Lanes.digit u e) t

theorem redTotals
    (hc : valid d a b c r = true) (hi : i < a) (hj : j < b) (hk : k < c) (ht : t ≤ r) :
    redTotal l d a b c s i j k id t =
      pack 4096 d.cols (redComponents l d a b c s i j k t) ∧
    ∀ e, e < d.cols → redComponents l d a b c s i j k t e ≤ t * 84 := by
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
    · unfold redComponents at *
      simp only [redTotal, redLane, id_eq, Packed5.pack_add, Packed5.pack_mul]
      rw [hp, ← pu, ← pv, ← pw]
    · intro e he
      have coeffProd (x y : Nat) : (x*y) % 5 ≤ 4 := by omega
      let x := coeff d.x l.ax a s t i
      let y := coeff d.y l.ay b s t j
      let z := coeff d.z l.az c s t k
      have h1 := Nat.mul_le_mul (coeffProd y z) (qu e he)
      have h2 := Nat.mul_le_mul (coeffProd x z) (qv e he)
      have h3 := Nat.mul_le_mul (coeffProd x y) (qw e he)
      dsimp only [x,y,z] at h1 h2 h3
      have h4 := hq e he
      unfold redComponents at h4 ⊢
      simp only [redTotal, redLane]
      omega

theorem redAt_row
    (hc : redAccepted l d a b c s f n h = true) (hr : s+f ≤ 48)
    (hi : i < a) (hj : j < b) (hk : k < c) (he : rowI l n h j k = i) :
    let u := read d.encoder (j+b*k)
    u < d.cols ∧ read d.decoder u = j+b*k ∧
    ∀ e, e < d.cols →
      redComponents l d a b c s i j k (s+f) e % 5 = if u = e then 1 else 0 := by
  rw [redAccepted, Bool.and_eq_true] at hc
  have hh : redRow l d a b c s f n h j k = true :=
    checked (checked hc.2 k hk) j hj
  simp only [redRow, he, if_pos hi, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  obtain ⟨⟨hu,hv⟩,hw⟩ := hh
  refine ⟨hu,hv,?_⟩
  have hp := hc.1
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hp
  rw [hp.1.1.2] at hw
  obtain ⟨h1,h2⟩ := redTotals (l:=l) (s:=s) hc.1 hi hj hk (Nat.le_refl _)
  exact Lanes.checked hu h1 (fun e he => by have := h2 e he; omega) hw

#print axioms redTotals
#print axioms redAt_row
end RectangularH3.OrbitFixed28.Five
