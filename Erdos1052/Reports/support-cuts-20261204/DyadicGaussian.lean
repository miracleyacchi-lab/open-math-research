import Std

namespace Erdos1052.DyadicGaussian

structure ZI where
  re : Int
  im : Int
  deriving DecidableEq

def mul (x y : ZI) : ZI := ⟨x.re*y.re-x.im*y.im, x.re*y.im+x.im*y.re⟩
def pow (z : ZI) : Nat → ZI
  | 0 => ⟨1, 0⟩
  | k+1 => mul (pow z k) z

theorem assoc (a b c : ZI) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp [mul]
  grind

theorem add_pow (z : ZI) (m n : Nat) : pow z (m+n) = mul (pow z m) (pow z n) := by
  induction n with
  | zero => simp [pow, mul]
  | succ n ih => simp [pow, ih, assoc]

theorem mul_pow (z : ZI) (m n : Nat) : pow z (m*n) = pow (pow z m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.mul_succ, add_pow, ih, pow]

def Shape (h : Int) (z : ZI) := ∃ k l : Int, z.re=1+8*h*k ∧ z.im=4*h*(2*l+1)
def NearOne (h : Int) (z : ZI) := ∃ k l : Int, z.re=1+8*h*k ∧ z.im=8*h*l

theorem squared {h : Int} {z : ZI} (hz : Shape h z) : Shape (2*h) (mul z z) := by
  obtain ⟨k,l,hr,hi⟩ := hz
  refine ⟨k+4*h*k*k-h*(2*l+1)*(2*l+1), l+4*h*k*(2*l+1), ?_, ?_⟩ <;> simp [mul,hr,hi] <;> grind

theorem deeper {h : Int} {z : ZI} (hz : Shape (2*h) z) : NearOne h z := by
  obtain ⟨k,l,hr,hi⟩ := hz
  exact ⟨2*k,2*l+1,by grind,by grind⟩

theorem near_mul {h : Int} {z w : ZI} (hz : NearOne h z) (hw : NearOne h w) :
    NearOne h (mul z w) := by
  obtain ⟨k,l,hr,hi⟩ := hz
  obtain ⟨a,b,wr,wi⟩ := hw
  exact ⟨k+a+8*h*(k*a-l*b),l+b+8*h*(k*b+l*a),by simp [mul,hr,hi,wr,wi];grind,
       by simp [mul,hr,hi,wr,wi];grind⟩

theorem near_pow {h : Int} {z : ZI} (hz : NearOne h z) (n : Nat) : NearOne h (pow z n) := by
  induction n with
  | zero => exact ⟨0,0,by simp [pow],by simp [pow]⟩
  | succ n ih => exact near_mul ih hz

theorem near_shape {h : Int} {z w : ZI} (hz : NearOne h z) (hw : Shape h w) :
    Shape h (mul z w) := by
  obtain ⟨k,l,hr,hi⟩ := hz
  obtain ⟨a,b,wr,wi⟩ := hw
  exact ⟨k+a+8*h*k*a-4*h*l*(2*b+1), b+4*h*k*(2*b+1)+l*(1+8*h*a),
        by simp [mul,hr,hi,wr,wi];grind,by simp [mul,hr,hi,wr,wi];grind⟩

theorem odd_pow {h : Int} {z : ZI} (hz : Shape h z) (k : Nat) :
    Shape h (pow z (2*k+1)) := by
  change Shape h (mul (pow z (2*k)) z)
  rw [mul_pow]
  apply near_shape _ hz
  apply near_pow
  have h2 := deeper (squared hz)
  simpa [pow,mul] using h2

theorem two_pow {h : Int} {z : ZI} (hz : Shape h z) (s : Nat) :
    Shape ((2:Int)^s*h) (pow z (2^s)) := by
  induction s with
  | zero => simpa [pow,mul] using hz
  | succ s ih =>
    have hh := squared ih
    rw [Nat.pow_succ,mul_pow]
    simpa [pow,mul,Int.pow_succ,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using hh

theorem shape_units {h : Int} {z : ZI} (hh : 0<h) (hz : Shape h z) :
    z.re+z.im ≠ 1 ∧ z.re+z.im ≠ -1 ∧ z.re-z.im ≠ 1 ∧ z.re-z.im ≠ -1 := by
  obtain ⟨k,l,hr,hi⟩ := hz
  have shift (s : Int) : 1+4*(h*(2*s+1)) ≠ 1 ∧ 1+4*(h*(2*s+1)) ≠ -1 := by
    have nz : h*(2*s+1) ≠ 0 := by
      have h0 : h≠0 := by omega
      have s0 : 2*s+1≠0 := by omega
      exact Int.mul_ne_zero h0 s0
    omega
  have hp : z.re+z.im=1+4*(h*(2*(k+l)+1)) := by grind
  have hm : z.re-z.im=1+4*(h*(2*(k-l-1)+1)) := by grind
  rw [hp,hm]
  exact ⟨(shift _).1,(shift _).2,(shift _).1,(shift _).2⟩

/-- A Gaussian power of 1 + 4hi, followed by multiplication by 1+i, has
neither coordinate equal to a unit for every positive exponent 2^s(2k+1). -/
theorem obstruction (h : Int) (hh : 0<h) (s k : Nat) :
    let z := pow ⟨1,4*h⟩ (2^s*(2*k+1))
    z.re+z.im ≠ 1 ∧ z.re+z.im ≠ -1 ∧ z.re-z.im ≠ 1 ∧ z.re-z.im ≠ -1 := by
  dsimp only
  rw [mul_pow]
  have hz : Shape h ⟨1,4*h⟩ := ⟨0,0,by simp,by simp⟩
  apply shape_units _ (odd_pow (two_pow hz s) k)
  exact Int.mul_pos (Int.pow_pos (by decide : (0:Int)<2)) hh

#print axioms obstruction
end Erdos1052.DyadicGaussian
