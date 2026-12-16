import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Rev

/-! Reversed Vandermonde dual columns. These give the marker identities
without constructing a family of quotient-ring interpolation polynomials. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators Matrix
variable {m : ℕ} (t : Fin m → ℂ) (hi : Function.Injective t)

def row (a i : Fin m) : ℂ := t i ^ a.rev.val
def col (i s : Fin m) : ℂ := (Matrix.vandermonde t)⁻¹ s.rev i

include hi in
theorem row_col (a s : Fin m) :
    ∑ i, row t a i * col t i s = if s=a then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul (Matrix.vandermonde t)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M s.rev a.rev) h
  simp only [Matrix.mul_apply,Matrix.vandermonde_apply,Matrix.one_apply,Fin.rev_inj] at hh
  simp only [row,col,mul_comm (t _ ^ _)]
  exact hh

include hi in
theorem col_row (i j : Fin m) :
    ∑ s, col t i s * row t s j = if i=j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv (Matrix.vandermonde t)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hi))
  have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M j i) h
  have ht := Equiv.sum_comp Fin.revPerm
    (fun a => Matrix.vandermonde t j a * (Matrix.vandermonde t)⁻¹ a i)
  rw [← Matrix.mul_apply] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · simpa only [Matrix.one_apply,eq_comm] using hh

include hi in
theorem moment (a s : Fin m) (r : ℕ) (ha : r≤a.val) :
    ∑ i, row t a i * t i ^ r * col t i s = if s.val+r=a.val then 1 else 0 := by
  let b : Fin m := ⟨a.val-r,by omega⟩
  have hb : b.rev.val=a.rev.val+r := by simp only [Fin.val_rev,b];omega
  have h (i) : row t a i * t i ^ r = row t b i := by rw [row,row,hb,pow_add]
  simp only [h,row_col t hi]
  have he : s=b ↔ s.val+r=a.val := by
    rw [Fin.ext_iff]
    dsimp [b]
    omega
  simp only [he]

def lift (s : Fin m) (v : Fin m → ℂ) : ℂ := ∑ i, row t s i * v i

include hi in
theorem recover (v : Fin m → ℂ) (i : Fin m) :
    ∑ s, col t i s * lift t s v = v i := by
  simp only [lift,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [←mul_assoc,←Finset.sum_mul,col_row t hi,ite_mul,one_mul,zero_mul]
  simp

variable [NeZero m]
def direct (r : ℕ) (s : Fin m) : ℂ :=
  lift t s (fun i => t i ^ r * col t i 0)

include hi in
theorem direct_tri (r : ℕ) (s : Fin m) (hr : r≤s.val) :
    direct t r s = if r=s.val then 1 else 0 := by
  simpa only [direct,lift,←mul_assoc,Fin.val_zero,zero_add] using moment t hi s 0 r hr

include hi in
theorem origin_ne (i : Fin m) : col t i 0≠0 := by
  intro h0
  have hz (n : ℕ) : ∀ a : Fin m, a.val=n → col t i a=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      have hr : ∑ s, col t i s * direct t n s = 0 := by
        rw [show (fun s => col t i s * direct t n s) =
          (fun s => col t i s * lift t s (fun j => t j ^ n * col t j 0)) from rfl,
          recover t hi,h0,mul_zero]
      rw [Finset.sum_eq_single a] at hr
      · rw [direct_tri t hi _ _ ha.ge,if_pos ha.symm,mul_one] at hr
        exact hr
      · intro s _ hs
        by_cases h : s.val<n
        · rw [ih s.val h s rfl,zero_mul]
        · rw [direct_tri t hi _ _ (by omega),if_neg (fun he => hs (Fin.ext (he.symm.trans ha.symm))),
            mul_zero]
      · simp
  have hr := col_row t hi i i
  simp only [show ∀ a, col t i a=0 from fun a => hz _ a rfl,zero_mul,Finset.sum_const_zero
    ] at hr
  exact zero_ne_one hr

#print axioms moment
#print axioms recover
#print axioms origin_ne
end
end RectangularH3.Four.Bins
