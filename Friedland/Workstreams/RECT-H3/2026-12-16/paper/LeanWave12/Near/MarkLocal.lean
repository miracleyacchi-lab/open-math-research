import CenteredCauchy
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! A first-gap receiving mark: two literal ordinary equations clear
each pair; the exact relation correction in the last labels then
gives a square centered Cauchy system on the remaining coordinates. -/
namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false

variable {T : Type*} [Fintype T] [DecidableEq T]
abbrev Coord (T : Type*) := Fin 3 × T

def basisVec (p : Coord T) (q : Coord T) : ℂ := if q=p then 1 else 0

def localY (j p : Coord T) : ℂ :=
  if j.1 = 0 then basisVec (0,j.2) p + basisVec (1,j.2) p else basisVec j p

def sumRel (Y : Coord T → Coord T → ℂ) : Option (Coord T) → Coord T → ℂ :=
  fun j p => j.elim (-(∑ t, Y t p)) (fun t => Y t p)

def rowDot (x y : Coord T → ℂ) : ℂ := ∑ i, x i * y i

def localVoice (j : Option (Coord T)) : ℂ :=
  j.elim 0 (fun p => if p.1 = 0 then 1 else 0)

def markDeriv (s : Option (Coord T) → ℂ) (P : Option (Coord T) → ℂ)
    (Y : Coord T → Coord T → ℂ) (f : Coord T → ℂ) (i : T) : ℂ :=
  ∑ j, ((P j - P (some (0,i))) / (s j - s (some (0,i)))) * rowDot (sumRel Y j) f

private theorem row_basis (i : Coord T) (f : Coord T → ℂ) :
    rowDot (basisVec i) f = f i := by
  classical
  simp [basisVec,rowDot,ite_mul]

omit [DecidableEq T] in
private theorem row_add (x y f : Coord T → ℂ) :
    rowDot (fun j => x j + y j) f = rowDot x f + rowDot y f := by
  simp [rowDot,add_mul,Finset.sum_add_distrib]

omit [Fintype T] in
private theorem loc_zero (i : T) :
    localY (0,i) = (fun j => basisVec (0,i) j + basisVec (1,i) j) := by
  funext j
  exact if_pos rfl

omit [Fintype T] in
private theorem loc_one (i : T) : localY (1,i) = basisVec (1,i) := by
  funext j
  exact if_neg (by decide : (1 : Fin 3) ≠ 0)

omit [Fintype T] in
private theorem loc_two (i : T) : localY (2,i) = basisVec (2,i) := by
  funext j
  exact if_neg (by decide : (2 : Fin 3) ≠ 0)

theorem local_pair (lam f : Coord T → ℂ) (hlam : Function.Injective lam) (i : T)
    (h0 : rowDot (localY (0,i)) f = 0)
    (h1 : rowDot (fun j => lam j * localY (0,i) j) f = 0) :
    f (0,i)=0 ∧ f (1,i)=0 := by
  have hz : f (0,i) + f (1,i) = 0 := by
    simpa only [loc_zero,row_add,row_basis] using h0
  have hx : lam (0,i)*f (0,i) + lam (1,i)*f (1,i) = 0 := by
    simpa [loc_zero,basisVec,rowDot,mul_add,add_mul,mul_assoc,mul_ite,ite_mul,
      Finset.sum_add_distrib] using h1
  apply pair_kernel (p := lam (0,i)) (q := lam (1,i)) _ hz hx
  intro h
  have z : (0 : Fin 3) = 1 := congrArg Prod.fst (hlam h)
  exact (by decide : (0 : Fin 3) ≠ 1) z

private theorem ordinary_remaining (f : Coord T → ℂ)
    (hf : ∀ i, f (0,i)=0 ∧ f (1,i)=0) (j : Coord T) :
    rowDot (localY j) f = if j.1 = 2 then f j else 0 := by
  rcases j with ⟨k,i⟩
  fin_cases k
  · change rowDot (fun p => basisVec (0,i) p + basisVec (1,i) p) f = 0
    simp only [row_add,row_basis,(hf i).1,(hf i).2,add_zero]
  · change rowDot (localY ((1 : Fin 3),i)) f = 0
    rw [loc_one,row_basis]
    exact (hf i).2
  · change rowDot (localY ((2 : Fin 3),i)) f = f ((2 : Fin 3),i)
    rw [loc_two,row_basis]

theorem local_mark_kernel (s : Option (Coord T) → ℂ)
    (hs : Function.Injective s) (lam f : Coord T → ℂ)
    (hlam : Function.Injective lam)
    (h0 : ∀ i, rowDot (localY (0,i)) f = 0)
    (h1 : ∀ i, rowDot (fun j => lam j * localY (0,i) j) f = 0)
    (hD : ∀ i, markDeriv s localVoice localY f i = 0) :
    f=0 := by
  classical
  have hp (i : T) := local_pair lam f hlam i (h0 i) (h1 i)
  have hrow := ordinary_remaining f hp
  have hnone : rowDot (sumRel localY none) f = -(∑ j : T, f (2,j)) := by
    simp only [sumRel,Option.elim_none,rowDot,neg_mul,Finset.sum_neg_distrib]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    change -(∑ j, rowDot (localY j) f) = _
    simp only [hrow,Fintype.sum_prod_type,Fin.sum_univ_three]
    simp [show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  have hsrow (j : Coord T) : rowDot (sumRel localY (some j)) f =
      if j.1 = 2 then f j else 0 := hrow j
  have H (i : T) :
      ∑ j, f (2,j) * ((s (some (2,j)) - s (some (0,i)))⁻¹ -
          (s none - s (some (0,i)))⁻¹) = 0 := by
    have hd := hD i
    simp only [markDeriv,Fintype.sum_option,hnone,hsrow,localVoice,
      Option.elim_some,Option.elim_none,if_true,Fintype.sum_prod_type,Fin.sum_univ_three] at hd
    simp only [show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,if_pos rfl,
      if_false,mul_zero,Finset.sum_const_zero,zero_add,add_zero,zero_sub,neg_div,one_div,
      neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib] at hd
    have hg : (∑ j : T, f (2,j) * ((s (some (2,j))-s (some (0,i)))⁻¹ -
        (s none-s (some (0,i)))⁻¹)) =
       (∑ j : T, (s (some (2,j))-s (some (0,i)))⁻¹ * f (2,j)) -
        (s none-s (some (0,i)))⁻¹ * (∑ j : T, f (2,j)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hg]
    linear_combination -hd
  have hz := centered_cauchy_kernel (fun j : T => s (some (2,j)))
    (fun i : T => s (some (0,i))) (s none)
    (fun i j h => by simpa using congrArg Prod.snd (Option.some.inj (hs h)))
    (fun i j h => by simpa using congrArg Prod.snd (Option.some.inj (hs h)))
    (fun i j h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst (Option.some.inj (hs h))))
    (fun i h => by cases hs h) (fun i h => by cases hs h)
    (by rfl) (fun i => f (2,i)) H
  funext ⟨k,i⟩
  fin_cases k
  · exact (hp i).1
  · exact (hp i).2
  · exact hz i

#print axioms local_mark_kernel
end
end RectangularH3.OneSided
