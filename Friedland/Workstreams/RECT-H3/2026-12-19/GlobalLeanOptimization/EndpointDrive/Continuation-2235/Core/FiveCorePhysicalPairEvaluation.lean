import FiveCorePhysicalPairMatrix
import FiveCorePhysicalPivotEvaluation
import FiveCoreArbitraryBlocks

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial
open scoped BigOperators

variable {G : Type*} [DecidableEq G] {a : ℕ} {n r h : G → ℕ}

/-- The physical row formulas over the shared coefficient ring. -/
noncomputable def physicalPairOver {K : Type*} [CommRing K]
    (x : ∀ s, Fin (r s) → Fin a → K) (y : ∀ s, Fin (r s) → Fin (n s) → K)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) K)
    (selected : Fin a → Prop) (s t : G) :
    Matrix (PhysicalPairRow a (n s) (n t) (r s) (h t)) (Fin (r s) × Fin (h t)) K := by
  classical
  exact fun row (ν,k) =>
      match row with
      | .snd u j => if ν=u then
          (F t *ᵥ (fun i : Fin a × Fin (n t) =>
            x s u i.1 * (Pi.single j 1 : Fin (n t) → K) i.2)) k else 0
      | .fst u i => if e : t=s then if ν=u then
          (F t *ᵥ (fun j : Fin a × Fin (n t) =>
            (Pi.single i 1 : Fin a → K) j.1 * y s u (e ▸ j.2))) k else 0 else 0
      | .omitted i j l => if ¬selected i ∧ k=l then x s ν i*y s ν j else 0
      | .chosen i j l => if selected i then x s ν i*y s ν j*F t k (i,l) else 0

theorem physicalPairOver_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L)
    (x : ∀ s, Fin (r s) → Fin a → K) (y : ∀ s, Fin (r s) → Fin (n s) → K)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) K)
    (selected : Fin a → Prop) (s t : G) :
    (physicalPairOver x y F selected s t).map f =
      physicalPairOver (fun s v i => f (x s v i)) (fun s v j => f (y s v j))
        (fun t => (F t).map f) selected s t := by
  classical
  apply Matrix.ext
  intro row j
  rcases j with ⟨ν,k⟩
  cases row with
  | snd u j =>
    by_cases hν : ν=u
    · subst ν
      simp only [Matrix.map_apply,physicalPairOver,if_true,f.map_mulVec]
      congr 2
      funext ij
      by_cases H : ij.2 = j <;> simp [Pi.single_apply, H]
    · simp [physicalPairOver,hν]
  | fst u i =>
    by_cases e : t=s
    · subst t
      by_cases hν : ν=u
      · subst ν
        simp only [Matrix.map_apply,physicalPairOver,dite_true,if_true,f.map_mulVec]
        congr 2
        funext ij
        by_cases H : ij.1 = i <;> simp [Pi.single_apply, H]
      · simp [physicalPairOver,hν]
    · simp [physicalPairOver,e]
  | omitted i j l =>
    by_cases H : ¬selected i ∧ k=l <;> simp [physicalPairOver,H]
  | chosen i j l =>
    by_cases H : selected i <;> simp [physicalPairOver,H]

/-- Original radial pivot and free columns from the SAME rank-one products,
read in an explicit original column permutation. -/
def rawBlockRadials {K : Type*} [CommRing K] (x : Fin R → Fin a → K)
    (y : Fin R → Fin b → K) : Matrix (Fin R) (Fin a × Fin b) K :=
  fun ν (i,j) => x ν i*y ν j

noncomputable def physicalBlockChart {K : Type*} [CommRing K]
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b) :
    Matrix (Fin H) (Fin a × Fin b) K :=
  let B := (rawBlockRadials x y).submatrix id (e ∘ Sum.inl)
  let C := (rawBlockRadials x y).submatrix id (e ∘ Sum.inr)
  (physicalPivotCols B C).transpose.submatrix id e.symm

theorem physicalBlockChart_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : Fin R → Fin a → K) (y : Fin R → Fin b → K)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b) :
    (physicalBlockChart x y e).map f =
      physicalBlockChart (fun ν i => f (x ν i)) (fun ν j => f (y ν j)) e := by
  let B := (rawBlockRadials x y).submatrix id (e ∘ Sum.inl)
  let C := (rawBlockRadials x y).submatrix id (e ∘ Sum.inr)
  have hB : B.map f =
      (rawBlockRadials (fun ν i => f (x ν i)) (fun ν j => f (y ν j))).submatrix id
        (e ∘ Sum.inl) := by
    apply Matrix.ext
    intro i j
    exact f.map_mul _ _
  have hC : C.map f =
      (rawBlockRadials (fun ν i => f (x ν i)) (fun ν j => f (y ν j))).submatrix id
        (e ∘ Sum.inr) := by
    apply Matrix.ext
    intro i j
    exact f.map_mul _ _
  change (((physicalPivotCols B C).map f).transpose.submatrix id e.symm) = _
  rw [physicalPivotCols_map,hB,hC]
  rfl

/-- Exact evaluator from the SAME shared variable dataset through the
physical pivot quotient to the numerical cotton test coefficients. -/
theorem physicalPairPolynomial_eval {σ : Type*}
    (x : ∀ s, Fin (r s) → Fin a → MvPolynomial σ ℂ)
    (y : ∀ s, Fin (r s) → Fin (n s) → MvPolynomial σ ℂ)
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (selected : Fin a → Prop) (s t : G) (z : σ → ℂ) :
    (physicalPairOver x y (fun g => physicalBlockChart (x g) (y g) (e g))
      selected s t).map (eval z) =
      physicalPairMatrix (fun g ν i => eval z (x g ν i)) (fun g ν j => eval z (y g ν j))
        (fun g => physicalBlockChart (fun ν i => eval z (x g ν i))
          (fun ν j => eval z (y g ν j)) (e g)) selected s t := by
  rw [physicalPairOver_map]
  have hF : (fun g => (physicalBlockChart (x g) (y g) (e g)).map (eval z)) =
      fun g => physicalBlockChart (fun ν i => eval z (x g ν i))
        (fun ν j => eval z (y g ν j)) (e g) := by
    funext g
    exact physicalBlockChart_map (eval z) _ _ _
  rw [hF]
  rfl

#print axioms physicalPairPolynomial_eval
end RectangularH3.FiveCorePoles.Cotangent
