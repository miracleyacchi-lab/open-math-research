import FiveCorePhysicalPairScale
import FiveCoreSharedPhysicalWitness

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

theorem physicalBlockChart_of_free
    (x : Fin R → Fin a → ℂ) (y : Fin R → Fin b → ℂ)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b)
    (Q : Matrix (Fin H) (Fin a × Fin b) ℂ) (d : ℂ) (hd : d ≠ 0)
    (hR : rawBlockRadials x y * Qᵀ = 0)
    (hfree : ∀ j k, Q k (e (.inr j)) = (d • (1 : Matrix (Fin H) (Fin H) ℂ)) j k) :
    physicalBlockChart x y e = ((physicalPivotBlock x y e).det / d) • Q := by
  let A := rawBlockRadials x y
  let B := physicalPivotBlock x y e
  let C := A.submatrix id (e ∘ Sum.inr)
  let U := Qᵀ.submatrix (e ∘ Sum.inl) id
  have hcoord (j : Fin R ⊕ Fin H) (k : Fin H) :
      (Matrix.of fun l k => Sum.elim (fun t => U t k)
        (fun t => (d • (1 : Matrix (Fin H) (Fin H) ℂ)) t k) l :
        Matrix (Fin R ⊕ Fin H) (Fin H) ℂ) j k = Q k (e j) := by
    cases j with
    | inl j => rfl
    | inr j => exact (hfree j k).symm
  have hBC : B * U + C * (d • (1 : Matrix (Fin H) (Fin H) ℂ)) = 0 := by
    apply Matrix.ext
    intro i k
    have hv := congrFun (congrFun hR i) k
    change (∑ j : Fin a × Fin b, A i j * Q k j) = 0 at hv
    rw [← e.sum_comp (fun j => A i j * Q k j), Fintype.sum_sum_type] at hv
    change (∑ j : Fin R, A i (e (.inl j)) * Q k (e (.inl j))) +
      (∑ j : Fin H, A i (e (.inr j)) * (d • (1 : Matrix (Fin H) (Fin H) ℂ)) j k) = 0
    simpa only [hfree] using hv
  have hQ := physicalPivotCols_readback B C U d hBC
  apply Matrix.ext
  intro k i
  have hi := congrFun (congrFun hQ (e.symm i)) k
  change B.det * (Matrix.of fun l k => Sum.elim (fun t => U t k)
    (fun t => (d • (1 : Matrix (Fin H) (Fin H) ℂ)) t k) l :
    Matrix (Fin R ⊕ Fin H) (Fin H) ℂ) (e.symm i) k =
      d * physicalPivotCols B C (e.symm i) k at hi
  rw [hcoord,e.apply_symm_apply] at hi
  change physicalPivotCols B C (e.symm i) k = (B.det / d)*Q k i
  apply (mul_left_cancel₀ hd)
  have hdiv : d * (B.det / d) = B.det := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm d B.det, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  rw [← hi, ← mul_assoc, hdiv]

variable {G : Type*} [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

/-- The original verified quotient need only be supplied in the target
block. Its free scalar and the common physical pivot determinant are
the only nonzero hypotheses for transfer to the new polynomial chart. -/
theorem local_physical_pair_of_checked_free
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (Q : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (d : ℂ) (s t : G) (selected : Fin a → Prop)
    (hd : d ≠ 0) (hdet : (physicalPivotBlock (x t) (y t) (e t)).det ≠ 0)
    (hR : rawBlockRadials (x t) (y t) * (Q t)ᵀ = 0)
    (hfree : ∀ j k, Q t k (e t (.inr j)) =
      (d • (1 : Matrix (Fin (h t)) (Fin (h t)) ℂ)) j k)
    (hc : Function.Injective (physicalPairMatrix x y Q selected s t).mulVec) :
    Function.Injective (physicalPairMatrix x y
      (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t).mulVec := by
  let scalar : G → ℂ := fun _ => (physicalPivotBlock (x t) (y t) (e t)).det / d
  have hi := physicalPair_scale_inj x y Q selected s t scalar (div_ne_zero hdet hd) hc
  have ht := physicalBlockChart_of_free (x t) (y t) (e t) (Q t) d hd hR hfree
  have he : physicalPairMatrix x y (fun g => scalar g • Q g) selected s t =
      physicalPairMatrix x y (fun g => physicalBlockChart (x g) (y g) (e g)) selected s t := by
    apply Matrix.ext
    intro row j
    rcases j with ⟨ν,k⟩
    cases row <;> simp only [physicalPairMatrix, ht, scalar]
  exact he ▸ hi

#print axioms local_physical_pair_of_checked_free
end RectangularH3.FiveCorePoles.Cotangent
