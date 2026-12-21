import ThirdG9PhysicalAxes0245

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

/-- Both derivatives belong to one actual original moved label. The
owner bases are their literal original coordinate targets. -/
structure G9MovedBridge0245 (a b r : ℕ) where
  leftOwner : Fin r
  rightOwner : Fin r
  label : Fin r
  dx : Fin a → ℂ
  dy : Fin b → ℂ

theorem g9_slice_eval_add_smul_left0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (x v : Fin a → ℂ) (y : Fin b → ℂ) (δ : ℂ) :
    g9SliceEval0005 w k (x+δ•v) y =
      g9SliceEval0005 w k x y + δ*g9SliceEval0005 w k v y := by
  simp only [g9SliceEval0005,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem g9_slice_eval_add_smul_right0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (x : Fin a → ℂ) (y v : Fin b → ℂ) (δ : ℂ) :
    g9SliceEval0005 w k x (y+δ•v) =
      g9SliceEval0005 w k x y + δ*g9SliceEval0005 w k x v := by
  simp only [g9SliceEval0005,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem g9_left_owner_slice_zero0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (x : Fin a → ℂ) (h : ∀ j, ∑ i, x i*w (i,j,k) = 0)
    (z : Fin b → ℂ) : g9SliceEval0005 w k x z = 0 := by
  unfold g9SliceEval0005
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [show (∀ i, x i*z j*w (i,j,k) = z j*(x i*w (i,j,k))) from fun i => by ring,
    ← Finset.mul_sum, h j, mul_zero]

theorem g9_right_owner_slice_zero0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (y : Fin b → ℂ) (h : ∀ i, ∑ j, y j*w (i,j,k) = 0)
    (z : Fin a → ℂ) : g9SliceEval0005 w k z y = 0 := by
  unfold g9SliceEval0005
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_assoc,← Finset.mul_sum,h i,mul_zero]

/-- Divide the two true radial constraints by the same nonzero δ.
The displayed right-hand factors retain the moved physical label and
the owner radicals come from the old tangent matrix, not another raw point. -/
theorem g9_actual_moved_radials0245 {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (s : G9MovedBridge0245 a b r) (δ : ℂ) (hδ : δ ≠ 0)
    (hx : x s.label = x s.leftOwner + δ•s.dx)
    (hy : y s.label = y s.rightOwner + δ•s.dy)
    (w : TensorIndex a b c → ℂ)
    (h : (tangentMatrix x y (fun t => Pi.single (group t) 1))ᵀ.mulVec w = 0) :
    g9SliceEval0005 w (group s.leftOwner) s.dx (y s.label) = 0 ∧
    g9SliceEval0005 w (group s.rightOwner) (x s.label) s.dy = 0 := by
  have H := g9_axis_owner_ordinary0245 x y group w h
  have hL := H.2 s.label (group s.leftOwner)
  have hR := H.2 s.label (group s.rightOwner)
  rw [hx,g9_slice_eval_add_smul_left0245,
    g9_left_owner_slice_zero0245 w _ _ (H.1 s.leftOwner).2,zero_add] at hL
  rw [hy,g9_slice_eval_add_smul_right0245,
    g9_right_owner_slice_zero0245 w _ _ (H.1 s.rightOwner).1,zero_add] at hR
  exact ⟨(mul_eq_zero.mp hL).resolve_left hδ,(mul_eq_zero.mp hR).resolve_left hδ⟩

#print axioms g9_actual_moved_radials0245
#print axioms g9_left_owner_slice_zero0245
#print axioms g9_right_owner_slice_zero0245
end
end RectangularH3.ThirdG9
