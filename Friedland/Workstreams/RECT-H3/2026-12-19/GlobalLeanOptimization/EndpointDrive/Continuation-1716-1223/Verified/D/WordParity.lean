import CachedReduced
namespace RectangularH3.QuotientBinary
open Binary (accum coeff)

def test (w i : ℕ) : ℕ := if w.testBit i then 1 else 0

theorem accum_add' (f : ℕ → ℕ) (n m : ℕ) :
    accum f (n+m) = accum f n ^^^ accum (fun i => f (n+i)) m := by
  induction m with
  | zero => simp [accum]
  | succ m ih =>
    change accum f (n+m) ^^^ f (n+m) = accum f n ^^^
      (accum (fun i => f (n+i)) m ^^^ f (n+m))
    rw [ih,Nat.xor_assoc]

theorem accum_xor' (f g : ℕ → ℕ) (n : ℕ) :
    accum (fun i => f i ^^^ g i) n = accum f n ^^^ accum g n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,ih]
    ac_rfl

theorem test_fold (w n i : ℕ) :
    test (w ^^^ (w >>> n)) i = test w i ^^^ test w (n+i) := by
  simp only [test,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases w.testBit i <;> cases w.testBit (n+i) <;> rfl

def fastParity (w : ℕ) : ℕ → ℕ
  | 0 => test w 0
  | d+1 => fastParity (w ^^^ (w >>> (2^d))) d

theorem fastParity_eq (w d : ℕ) : fastParity w d = accum (test w) (2^d) := by
  induction d generalizing w with
  | zero => simp [fastParity,accum]
  | succ d ih =>
    rw [fastParity,ih,pow_succ,Nat.mul_two,accum_add',←accum_xor']
    exact accum_eq (fun i _ => test_fold w (2^d) i)

theorem maskedParity_eq (w n d : ℕ) (h : n≤2^d) :
    fastParity (w &&& (2^n-1)) d = accum (test w) n := by
  rw [fastParity_eq,show 2^d=n+(2^d-n) by omega,accum_add']
  have hz : accum (fun i => test (w &&& (2^n-1)) (n+i)) (2^d-n)=0 := by
    induction (2^d-n) with
    | zero => rfl
    | succ m ih =>
      rw [accum,ih]
      simp [test,Nat.not_lt.mpr (Nat.le_add_right n m)]
  rw [hz,Nat.xor_zero]
  apply accum_eq
  intro i hi
  simp [test,hi]

theorem accum_masked_and (x y n d : ℕ) (h : n≤2^d) :
    fastParity ((x &&& y) &&& (2^n-1)) d =
      accum (fun i => if x.testBit i && y.testBit i then 1 else 0) n := by
  rw [maskedParity_eq _ _ _ h]
  apply accum_eq
  intro i hi
  simp [test]

#print axioms accum_masked_and
end RectangularH3.QuotientBinary
