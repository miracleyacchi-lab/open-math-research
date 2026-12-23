import FourCyclicPolynomialDegree1338
import Mathlib.Algebra.Polynomial.Coeff
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

theorem cyclic_poly_coeff_at1338 {l : ℕ}
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (d : Fin l→ℕ)
    (g : Fin l→ℂ[X]) (j : Fin l) (p : ℕ) :
    (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π j)).coeff p =
      (g (π j)).coeff p+β j*(if d j≤p then (g j).coeff (p-d j) else 0) := by
  rw [cyclic_poly_mulVec_at1338,coeff_add,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem cyclic_poly_coeff_zero_above1338 {l N : ℕ}
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (d : Fin l→ℕ)
    (hβ : ∀j,β j≠0) (hd : ∀j,0<d j)
    (g : Fin l→ℂ[X])
    (hf : ∀ i, ((cyclicPolyMatrix1338 π β d)*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β d)*ᵥ g) i)<N)
    (j : Fin l) (p : ℕ) (hp : N≤p+d j) :
    (g j).coeff p=0 := by
  by_cases hz : g j=0
  · simp [hz]
  · have hh:=cyclic_poly_degree_bound1338 π β d hβ hd g hf j hz
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem cyclic_poly_coeff_origin1338 {l : ℕ}
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (d : Fin l→ℕ)
    (hd : ∀j,0<d j) (g : Fin l→ℂ[X]) (i : Fin l) :
    (((cyclicPolyMatrix1338 π β d)*ᵥ g) i).coeff 0=(g i).coeff 0 := by
  obtain ⟨j,rfl⟩:=π.surjective i
  rw [cyclic_poly_coeff_at1338]
  rw [if_neg (not_le.mpr (hd j)),mul_zero,add_zero]

/-- q is at least one. At width q+1 the final column is exactly
the shifted constant term on U and zero on W. -/
theorem cyclic_width_q1_top1338 {l q v : ℕ} (hq : 0<q)
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (hβ : ∀j,β j≠0)
    (g : Fin l→ℂ[X])
    (hf : let d := fun j : Fin l=>if j.val<l-v then q else q+1
      ∀ i, ((cyclicPolyMatrix1338 π β d)*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β d)*ᵥ g) i)<q+1) :
    let d := fun j : Fin l=>if j.val<l-v then q else q+1
    ∀j, (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π j)).coeff q=
      if j.val<l-v then β j*(g j).coeff 0 else 0 := by
  dsimp only at hf ⊢
  let d := fun j : Fin l=>if j.val<l-v then q else q+1
  have hd (j : Fin l) : 0<d j := by
    unfold d
    split_ifs <;> omega
  have hc (j : Fin l) : q+1≤q+d (π j) := by have := hd (π j);omega
  intro j
  change (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π j)).coeff q=_
  rw [cyclic_poly_coeff_at1338,cyclic_poly_coeff_zero_above1338 π β d hβ hd g hf (π j) q (hc j),zero_add]
  by_cases hj:j.val<l-v
  · have hDj : d j=q := if_pos hj
    rw [hDj,if_pos (le_refl q),Nat.sub_self,if_pos hj]
  · have hDj : d j=q+1 := if_neg hj
    rw [hDj,if_neg (by omega : ¬q+1≤q),mul_zero,if_neg hj]

/-- At width q+2 the final column obtains U's linear coefficient and
W's constant coefficient. This is the exact comparison in §6.13(iii). -/
theorem cyclic_width_q2_top1338 {l q v : ℕ} (hq : 0<q)
    (π : Equiv.Perm (Fin l)) (β : Fin l→ℂ) (hβ : ∀j,β j≠0)
    (g : Fin l→ℂ[X])
    (hf : let d := fun j : Fin l=>if j.val<l-v then q else q+1
      ∀ i, ((cyclicPolyMatrix1338 π β d)*ᵥ g) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 π β d)*ᵥ g) i)<q+2) :
    let d := fun j : Fin l=>if j.val<l-v then q else q+1
    ∀j, (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π j)).coeff (q+1)=
      β j*(if j.val<l-v then (g j).coeff 1 else (g j).coeff 0) := by
  dsimp only at hf ⊢
  let d := fun j : Fin l=>if j.val<l-v then q else q+1
  have hd (j : Fin l) : 0<d j := by
    unfold d
    split_ifs <;> omega
  have hc (j : Fin l) : q+2≤q+1+d (π j) := by have := hd (π j);omega
  intro j
  change (((cyclicPolyMatrix1338 π β d)*ᵥ g) (π j)).coeff (q+1)=_
  rw [cyclic_poly_coeff_at1338,cyclic_poly_coeff_zero_above1338 π β d hβ hd g hf (π j) (q+1) (hc j),zero_add]
  by_cases hj:j.val<l-v
  · have hDj : d j=q := if_pos hj
    rw [hDj,if_pos (by omega : q≤q+1),show q+1-q=1 by omega,if_pos hj]
  · have hDj : d j=q+1 := if_neg hj
    rw [hDj,if_pos (le_refl (q+1)),Nat.sub_self,if_neg hj]

#print axioms cyclic_poly_coeff_zero_above1338
#print axioms cyclic_poly_coeff_origin1338
#print axioms cyclic_width_q1_top1338
#print axioms cyclic_width_q2_top1338
end
end RectangularH3.Four.V24
