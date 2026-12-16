import SymmetricBlockSlice

namespace RectangularH3.MultiBlock23
open scoped BigOperators

abbrev Label (s p q : ℕ) := Fin s × (Fin p × Fin q)

variable {F : Type*} [CommSemiring F]
variable {a s p q m n : ℕ}

def labelEquiv : Label s p q ≃ Fin (s*(p*q)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def packedX (x : Label s p q → Fin a → F) : Fin (s*(p*q)) → Fin a → F :=
  fun t => x (labelEquiv.symm t)

def packedY (y : Label s p q → Fin m → F) : Fin (s*(p*q)) → Fin (p*m) → F :=
  fun t b =>
    let g : Label s p q := labelEquiv.symm t
    let d : Fin p × Fin m := finProdFinEquiv.symm b
    if g.2.1 = d.1 then y g d.2 else 0

def packedZ (z : Label s p q → Fin n → F) : Fin (s*(p*q)) → Fin (q*n) → F :=
  fun t c =>
    let g : Label s p q := labelEquiv.symm t
    let d : Fin q × Fin n := finProdFinEquiv.symm c
    if g.2.2 = d.1 then z g d.2 else 0

def LocalFull (x : Label s p q → Fin a → F) (y : Label s p q → Fin m → F)
    (z : Label s p q → Fin n → F) : Prop :=
  ∀ i j (Q : Fin a → Fin m → Fin n → F),
    ∃ (va : Fin s → Fin a → F) (vb : Fin s → Fin p → Fin m → F)
      (vc : Fin s → Fin q → Fin n → F),
      ∀ u β γ,
        (∑ l : Fin s,
          (va l u * y (l,i,j) β * z (l,i,j) γ +
          (∑ i' : Fin p, x (l,i',j) u * vb l i' β * z (l,i',j) γ) +
          (∑ j' : Fin q, x (l,i,j') u * y (l,i,j') β * vc l j' γ))) = Q u β γ

theorem velocity_of_local
    (x : Label s p q → Fin a → F) (y : Label s p q → Fin m → F)
    (z : Label s p q → Fin n → F) (h : LocalFull x y z)
    (out : Fin a × Fin (p*m) × Fin (q*n) → F) :
    ∃ (A : Fin (s*(p*q)) → Fin a → F)
      (B : Fin (s*(p*q)) → Fin (p*m) → F) (C : Fin (s*(p*q)) → Fin (q*n) → F),
      ∀ u b c, (∑ t : Fin (s*(p*q)),
        (A t u * (packedY y t b * packedZ z t c) +
         packedX x t u * (B t b * packedZ z t c) +
         packedX x t u * (packedY y t b * C t c))) = out (u,b,c) := by
  classical
  let et : Label s p q ≃ Fin (s*(p*q)) := labelEquiv
  let eb : Fin p × Fin m ≃ Fin (p*m) := finProdFinEquiv
  let ec : Fin q × Fin n ≃ Fin (q*n) := finProdFinEquiv
  let Q (i : Fin p) (j : Fin q) (u : Fin a) (β : Fin m) (γ : Fin n) :=
    out (u, eb (i,β), ec (j,γ))
  choose va vb vc hv using fun i j => h i j (Q i j)
  let A (t : Fin (s*(p*q))) (u : Fin a) :=
    va (et.symm t).2.1 (et.symm t).2.2 (et.symm t).1 u
  let B (t : Fin (s*(p*q))) (b : Fin (p*m)) :=
    vb (eb.symm b).1 (et.symm t).2.2 (et.symm t).1 (et.symm t).2.1 (eb.symm b).2
  let C (t : Fin (s*(p*q))) (c : Fin (q*n)) :=
    vc (et.symm t).2.1 (ec.symm c).1 (et.symm t).1 (et.symm t).2.2 (ec.symm c).2
  refine ⟨A,B,C,?_⟩
  intro u b c
  obtain ⟨⟨i,β⟩, rfl⟩ := eb.surjective b
  obtain ⟨⟨j,γ⟩, rfl⟩ := ec.surjective c
  rw [← et.sum_comp]
  simp only [Fintype.sum_prod_type, A, B, C, packedX, packedY, packedZ]
  simp only [et, eb, ec, Equiv.symm_apply_apply]
  change _ = Q i j u β γ
  rw [← hv i j u β γ]
  simp [Finset.sum_add_distrib, mul_ite, ite_mul, mul_assoc, Finset.sum_ite_irrel]

#print axioms velocity_of_local
end RectangularH3.MultiBlock23
