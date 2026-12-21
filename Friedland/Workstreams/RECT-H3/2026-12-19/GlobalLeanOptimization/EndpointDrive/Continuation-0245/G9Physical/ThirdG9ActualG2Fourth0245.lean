import ThirdG9ActualG2Triple0203

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {m : ℕ}

/-- Coefficient matrix of the original fourth test, retaining x_k and
freeing exactly the original y_k (no new marked vector). -/
def g2LiteralFourth0245 {R : Type*} [CommSemiring R]
    (M : Matrix I J R) (x : I → R) : Matrix (Fin 1) J R :=
  fun _ j => (M.vecMul x) j

theorem g2_fourth_kernel0245 (M : Matrix I J K) (x : I → K) (y : J → K) :
    (g2LiteralFourth0245 M x).mulVec y = 0 ↔ dotProduct (M.vecMul x) y = 0 := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    exact h

theorem g2_fourth_rank0245 (M : Matrix I J K) (x : I → K) (j : J)
    (hj : (M.vecMul x) j ≠ 0) : (g2LiteralFourth0245 M x).rank = 1 := by
  classical
  let c : Fin 1 ↪ J := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
  let A := g2LiteralFourth0245 M x
  have hD : A.submatrix id c = Matrix.diagonal (fun _ : Fin 1 => (M.vecMul x) j) := by
    ext u v
    have huv : u = v := Subsingleton.elim _ _
    change (M.vecMul x) j = diagonal (fun _ : Fin 1 => (M.vecMul x) j) u v
    simp [huv]
  have hdet : (A.submatrix id c).det ≠ 0 := by
    rw [hD, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hj)
  have hR := A.rank_submatrix_le id c
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hR
  exact le_antisymm (A.rank_le_card_height.trans_eq (Fintype.card_fin _)) hR

omit [Fintype J] in
theorem g2_fourth_map0245 {R U : Type*} [CommSemiring R] [CommSemiring U]
    (f : R →+* U) (M : Matrix I J R) (x : I → R) :
    (g2LiteralFourth0245 M x).map f = g2LiteralFourth0245 (M.map f) (f ∘ x) := by
  ext u j
  simp [g2LiteralFourth0245, Matrix.vecMul, dotProduct]

/-- At a non-left-radical original x_k, the fourth test is an exact
single homogeneous equation costing one y_k coordinate. The chart
transports all previous raw coordinates, including x_k. -/
theorem g2_actual_fourth_original_charts0245
    (d : MvPolynomial (Fin m) K) (M : Matrix I J (Localization.Away d))
    (xk : I → Localization.Away d) :
    ∃ C : (Fin 1 ↪ J) → W2.KernelChart d J (Fintype.card J-1),
      ∀ (z : Fin m → K) (hz : eval z d ≠ 0) (yk : J → K),
        let f := g7PathEval d z hz
        let b := (M.map f).vecMul (f ∘ xk)
        b ≠ 0 → dotProduct b yk = 0 →
        ∃ j : Fin 1 ↪ J, W2.ReadKernelChart d (C j) z hz yk := by
  classical
  let A := g2LiteralFourth0245 M xk
  have h := W2.finite_charts_for_original_right (P:=Fin 1) d A
  rw [Fintype.card_fin] at h
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro z hz yk
  dsimp only
  intro hb hk
  let f := g7PathEval d z hz
  have hEq : A.map f = g2LiteralFourth0245 (M.map f) (f ∘ xk) :=
    g2_fourth_map0245 f.toRingHom M xk
  have hex : ∃ j, ((M.map f).vecMul (f ∘ xk)) j ≠ 0 := by
    by_contra! h0
    exact hb (funext h0)
  obtain ⟨j,hj⟩ := hex
  exact hC z hz yk (by rw [hEq]; exact g2_fourth_rank0245 _ _ j hj)
    (by rw [hEq]; exact (g2_fourth_kernel0245 _ _ _).mpr hk)

#print axioms g2_fourth_rank0245
#print axioms g2_fourth_kernel0245
#print axioms g2_actual_fourth_original_charts0245
end RectangularH3.ThirdG9
