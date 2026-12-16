import PackedGF2Fast

/-! A stripe combines c successive GF(2) right-inverse equations.
Every coefficient is still read from a literal three-arm factor list.
One natural-number multiplication applies a binary pattern (c digits in
base 2^n) simultaneously to all c rows, without interdigit carries. -/
namespace RectangularH3.Binary.Stripe
open FastBinary (Tree)

structure Data where
  x : Nat
  y : Nat
  z : Nat
  u : Tree
  v : Tree
  w : Tree
  mask : Tree

def pack (n : Nat) (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2^n * pack n f (s+1) k + f s

def flag (d : Data) (c t k : Nat) : Nat := if coeff d.z c t k then 1 else 0

def unit (n b c i j k : Nat) : Nat := (2^slot b c i j k) % 2^n

def block (d : Data) (a b n i j t : Nat) : Nat :=
  let x := coeff d.x a t i
  let y := coeff d.y b t j
  let z := d.mask.at t
  (if y then z*(FastBinary.word d.u a t i % 2^n) else 0) ^^^
  (if x then z*(FastBinary.word d.v b t j % 2^n) else 0) ^^^
  (if x && y then d.w.at t else 0)

def maskOK (d : Data) (n c r : Nat) :=
  checkRange (fun t => d.mask.at t == pack n (flag d c t) 0 c) r

def rowOK (d : Data) (a b c r i j : Nat) :=
  let n := a*b*c
  accum (block d a b n i j) r == pack n (unit n b c i j) 0 c

def check (d : Data) (a b c r : Nat) :=
  maskOK d (a*b*c) c r && checkRange (fun i => checkRange (rowOK d a b c r i) b) a

theorem bit_pack {c n k e : Nat} (f : Nat → Nat) (hf : ∀ i, f i < 2^n)
    (s : Nat) (hk : k<c) (he : e<n) :
    (pack n f s c).testBit (n*k+e)=(f (s+k)).testBit e := by
  induction c generalizing s k with
  | zero => omega
  | succ c ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (hf s)]
    cases k with
    | zero => simp [he]
    | succ k =>
      rw [Nat.mul_succ,if_neg (by omega),
        show n*k+n+e-n=n*k+e by omega,show s+k.succ=s+1+k by omega]
      exact ih (s+1) (by omega)

theorem scale (n : Nat) (f : Nat → Nat) (s c w : Nat) :
    pack n f s c * w=pack n (fun i => f i * w) s c := by
  induction c generalizing s with
  | zero => simp [pack]
  | succ c ih => rw [pack,Nat.add_mul,Nat.mul_assoc,ih,pack]

theorem scale_bit {c n k e : Nat} {d : Data} {r t : Nat}
    (H : maskOK d n c r=true) (ht : t<r) (hk : k<c) (he : e<n) (w : Nat) :
    (d.mask.at t*(w % 2^n)).testBit (n*k+e)=
      (if coeff d.z c t k then w.testBit e else false) := by
  have hf (i : Nat) : flag d c t i * (w % 2^n) < 2^n := by
    unfold flag
    split
    · rw [Nat.one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.zero_mul]; exact Nat.two_pow_pos _
  rw [eq_of_beq (checked H t ht),scale,bit_pack _ hf _ hk he,Nat.zero_add]
  unfold flag
  split
  · simp [Nat.testBit_mod_two_pow,he]
  simp

theorem target_bit {n b c i j k e : Nat} (hk : k<c) (he : e<n) :
    (pack n (unit n b c i j) 0 c).testBit (n*k+e) = decide (slot b c i j k=e) := by
  have h (x : Nat) : unit n b c i j x<2^n := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [bit_pack _ h _ hk he,Nat.zero_add]
  simp [unit,Nat.testBit_two_pow,he]

theorem by_planes {d : Data} {a b c r : Nat} (h : maskOK d (a*b*c) c r=true)
    (g : checkRange (fun i => checkRange (rowOK d a b c r i) b) a=true) :
    check d a b c r=true := Bool.and_eq_true_iff.mpr ⟨h,g⟩

#print axioms bit_pack
#print axioms scale_bit
#print axioms target_bit
#print axioms by_planes
end RectangularH3.Binary.Stripe
