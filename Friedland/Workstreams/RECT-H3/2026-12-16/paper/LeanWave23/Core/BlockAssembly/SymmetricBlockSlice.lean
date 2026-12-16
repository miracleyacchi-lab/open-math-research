import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
/-! Blockwise assembly for genuine paired-support tensor tangent spaces. -/

namespace RectangularH3.SymmetricBlocks

open scoped BigOperators

abbrev Label (p q : ℕ) := Fin p × Fin q

variable {F : Type*} [CommSemiring F]
variable {a p q m n : ℕ}

/-- All third labels are retained; the first factors have no support constraint. -/
def packedX (x : Label p q → Fin a → F) : Fin (p*q) → Fin a → F :=
  fun t => x (finProdFinEquiv.symm t)

/-- Only the label's own second block is supported. -/
def packedY (y : Label p q → Fin m → F) : Fin (p*q) → Fin (p*m) → F :=
  fun t b =>
    let g : Label p q := finProdFinEquiv.symm t
    let d : Fin p × Fin m := finProdFinEquiv.symm b
    if g.1 = d.1 then y g d.2 else 0

/-- Only the label's own third block is supported. -/
def packedZ (z : Label p q → Fin n → F) : Fin (p*q) → Fin (q*n) → F :=
  fun t c =>
    let g : Label p q := finProdFinEquiv.symm t
    let d : Fin q × Fin n := finProdFinEquiv.symm c
    if g.2 = d.1 then z g d.2 else 0

/-- A target block sees one A arm, all B arms with its third group, and
all C arms with its second group. Each pair-dependent velocity is local
to this target; no compatibility between different targets is assumed. -/
def LocalFull (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) : Prop :=
  ∀ i j (Q : Fin a → Fin m → Fin n → F),
    ∃ (va : Fin a → F) (vb : Fin p → Fin m → F) (vc : Fin q → Fin n → F),
      ∀ u β γ,
        va u * y (i,j) β * z (i,j) γ +
          (∑ i' : Fin p, x (i',j) u * vb i' β * z (i',j) γ) +
          (∑ j' : Fin q, x (i,j') u * y (i,j') β * vc j' γ) = Q u β γ


/-- Reindex the local block velocities to the real global coefficient arrays. -/
theorem velocity_of_local
    (x : Label p q → Fin a → F) (y : Label p q → Fin m → F)
    (z : Label p q → Fin n → F) (h : LocalFull x y z)
    (out : Fin a × Fin (p*m) × Fin (q*n) → F) :
    ∃ (A : Fin (p*q) → Fin a → F)
      (B : Fin (p*q) → Fin (p*m) → F) (C : Fin (p*q) → Fin (q*n) → F),
      ∀ u b c, (∑ t : Fin (p*q),
        (A t u * (packedY y t b * packedZ z t c) +
         packedX x t u * (B t b * packedZ z t c) +
         packedX x t u * (packedY y t b * C t c))) = out (u,b,c) := by
  classical
  let et : Label p q ≃ Fin (p*q) := finProdFinEquiv
  let eb : Fin p × Fin m ≃ Fin (p*m) := finProdFinEquiv
  let ec : Fin q × Fin n ≃ Fin (q*n) := finProdFinEquiv
  let Q (i : Fin p) (j : Fin q) (u : Fin a) (β : Fin m) (γ : Fin n) :=
    out (u, eb (i,β), ec (j,γ))
  choose va vb vc hv using fun i j => h i j (Q i j)
  let A (t : Fin (p*q)) (u : Fin a) := va (et.symm t).1 (et.symm t).2 u
  let B (t : Fin (p*q)) (b : Fin (p*m)) :=
    vb (eb.symm b).1 (et.symm t).2 (et.symm t).1 (eb.symm b).2
  let C (t : Fin (p*q)) (c : Fin (q*n)) :=
    vc (et.symm t).1 (ec.symm c).1 (et.symm t).2 (ec.symm c).2
  refine ⟨A,B,C,?_⟩
  intro u b c
  obtain ⟨⟨i,β⟩, rfl⟩ := eb.surjective b
  obtain ⟨⟨j,γ⟩, rfl⟩ := ec.surjective c
  rw [← et.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [A, B, C, et.symm_apply_apply, eb.symm_apply_apply, ec.symm_apply_apply,
    packedX, packedY, packedZ, et, eb, ec]
  change _ = Q i j u β γ
  rw [← hv i j u β γ]
  simp [Finset.sum_add_distrib, mul_ite, ite_mul, mul_assoc, Finset.sum_ite_irrel]

#print axioms velocity_of_local
end RectangularH3.SymmetricBlocks

