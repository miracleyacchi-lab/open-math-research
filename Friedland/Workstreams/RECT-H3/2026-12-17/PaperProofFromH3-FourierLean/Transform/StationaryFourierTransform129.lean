import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-! Exact Fourier synthesis for each of the two axes in Cycles §2.
This module has no hypothesis about generic or physical chart ranks. -/
namespace RectangularH3.StationaryFourier129
open scoped BigOperators
open Matrix

variable {F : Type*} [Field F] {n p q : ℕ}

def charAt (r : F) (i j : Fin n) : F := r ^ (i.val*j.val)

def synth (r : F) (x : Fin n → F) : Fin n → F :=
  fun j => ∑ i, charAt r i j * x i

theorem synth_eq_vandermonde (r : F) :
    synth (n := n) r = (Matrix.vandermonde fun j : Fin n => r ^ j.val).mulVec := by
  funext x j
  simp only [synth,charAt,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm i.val j.val, pow_mul]

theorem synth_bijective {r : F}
    (h : Function.Injective (fun j : Fin n => r ^ j.val)) :
    Function.Bijective (synth (n := n) r) := by
  rw [synth_eq_vandermonde]
  have hDet := Matrix.det_vandermonde_ne_zero_iff.mpr h
  have hU := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hU,
    Matrix.mulVec_surjective_iff_isUnit.mpr hU⟩

theorem exists_complex_root (hn : 0 < n) :
    ∃ r : ℂ, r^n=1 ∧ Function.Bijective (synth (n := n) r) := by
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  refine ⟨_, h.pow_eq_one, synth_bijective ?_⟩
  intro i j he
  exact Fin.ext (h.pow_inj i.isLt j.isLt he)

theorem char_add [NeZero n] {r : F} (hr : r^n=1) (i k j : Fin n) :
    charAt r (i+k) j = charAt r i j * charAt r k j := by
  unfold charAt
  rw [Fin.val_add]
  simp only [pow_mul]
  rw [←pow_eq_pow_mod (i.val+k.val) hr, pow_add, mul_pow]

theorem char_one [NeZero n] {r : F} (hr : r^n=1) (j : Fin n) :
    charAt r 1 j = r^j.val := by
  unfold charAt
  rw [Fin.val_one', pow_mul, ←pow_eq_pow_mod 1 hr, pow_one]

/-- The frequency shift is cyclic, including the last/first wrap. -/
theorem synth_shift [NeZero n] {r : F} (hr : r^n=1) (x : Fin n → F) (j : Fin n) :
    synth r (fun i => x (i-1)) j = r^j.val * synth r x j := by
  unfold synth
  symm
  calc
    _ = ∑ i : Fin n, charAt r (i+1) j * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [char_add hr, char_one hr]
      ring
    _ = ∑ i : Fin n, charAt r i j * x (i-1) := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ ?_
      intro i
      change charAt r (i+1) j * x i = charAt r (i+1) j * x ((i+1)-1)
      rw [add_sub_cancel_right]

theorem synth_add (r : F) (x y : Fin n → F) (j : Fin n) :
    synth r (fun i => x i+y i) j = synth r x j+synth r y j := by
  simp only [synth,mul_add,Finset.sum_add_distrib]

theorem synth_sub (r : F) (x y : Fin n → F) (j : Fin n) :
    synth r (fun i => x i-y i) j = synth r x j-synth r y j := by
  simp only [synth,mul_sub,Finset.sum_sub_distrib]

theorem synth_scale (r d : F) (x : Fin n → F) (j : Fin n) :
    synth r (fun i => d*x i) j = d*synth r x j := by
  unfold synth
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def synthTwo (xi zeta : F) (x : Fin p → Fin q → F) : Fin p → Fin q → F :=
  fun a j => synth xi (fun k => synth zeta (x k) j) a

theorem synthTwo_bijective {xi zeta : F}
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val)) :
    Function.Bijective (synthTwo (p := p) (q := q) xi zeta) := by
  classical
  obtain ⟨ix,sx⟩ := synth_bijective hxi
  obtain ⟨iz,sz⟩ := synth_bijective hzeta
  constructor
  · intro x y he
    funext k
    apply iz
    funext j
    have h := ix (show synth xi (fun k => synth zeta (x k) j) =
        synth xi (fun k => synth zeta (y k) j) from
      funext fun a => congrFun (congrFun he a) j)
    exact congrFun h k
  · intro x
    choose w hw using fun j : Fin q => sx (fun a => x a j)
    choose v hv using fun k : Fin p => sz (fun j => w j k)
    refine ⟨v,?_⟩
    funext a j
    change synth xi (fun k => synth zeta (v k) j) a = x a j
    have h : (fun k => synth zeta (v k) j) = w j :=
      funext fun k => congrFun (hv k) j
    exact congrFun (congrArg (synth xi) h |>.trans (hw j)) a

theorem synthTwo_sub (xi zeta : F) (x y : Fin p → Fin q → F) (a : Fin p) (j : Fin q) :
    synthTwo xi zeta (fun k i => x k i-y k i) a j =
      synthTwo xi zeta x a j-synthTwo xi zeta y a j := by
  simp only [synthTwo,synth_sub]

theorem synthTwo_scale (xi zeta u : F) (x : Fin p → Fin q → F) (a : Fin p) (j : Fin q) :
    synthTwo xi zeta (fun k i => u*x k i) a j = u*synthTwo xi zeta x a j := by
  simp only [synthTwo,synth_scale]

/-- Multiplication by the two scalar roots advances the two Fourier
indices simultaneously, so output coefficients read their predecessors. -/
theorem synthTwo_shift [NeZero p] [NeZero q] {xi zeta : F}
    (hx : xi^p=1) (hz : zeta^q=1) (x : Fin p → Fin q → F)
    (a : Fin p) (j : Fin q) :
    synthTwo xi zeta (fun k i => x (k-1) (i-1)) a j =
      (xi^a.val*zeta^j.val)*synthTwo xi zeta x a j := by
  simp only [synthTwo,synth_shift hz,synth_scale]
  rw [synth_shift hx (fun k => synth zeta (x k) j) a]
  ring

#print axioms exists_complex_root
#print axioms synth_shift
#print axioms synthTwo_bijective
#print axioms synthTwo_shift
end RectangularH3.StationaryFourier129
