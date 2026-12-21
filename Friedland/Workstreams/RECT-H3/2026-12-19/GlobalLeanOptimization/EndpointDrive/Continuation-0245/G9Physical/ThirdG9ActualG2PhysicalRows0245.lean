import ThirdG9MovedTransport0245
import ThirdG9OriginalSliceEquations0005

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

/-- A physical last star contributes one coupled equation, exactly the
sum of the two prescribed source evaluations on this same X/Y crossing.
The ordinary donor directions are not changed in making this readback. -/
theorem g9_physical_shared_bridge0245 {a b c r : ℕ}
    {base : Fin r → Fin c → ℂ} {order : Fin r → ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (extra : Fin r → Fin c → ℂ) (p : G9WeightedPick2342 base order)
    (w : TensorIndex a b c → ℂ) (P Q : Fin c)
    (h : extra p.earlier = Pi.single P 1 + Pi.single Q 1) :
    (∑ u : TensorIndex a b c,
      (g9WeightedFactor2342 x y p u.1 u.2.1 * extra p.earlier u.2.2) * w u) =
    let C (k : Fin c) :=
      if p.reverse then g9SliceEval0005 w k (x p.later) (y p.earlier)
      else g9SliceEval0005 w k (x p.earlier) (y p.later)
    C P + C Q := by
  rw [g9_weighted_cross_slice0005,h]
  simp [Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul,Finset.sum_ite_eq']
  split <;> simp_all

def g9SliceMatrix0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ) (k : Fin c) :
    Matrix (Fin a) (Fin b) ℂ := fun i j => w (i,j,k)

def g2MatrixRows0245 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (xβ v xk : I → ℂ) (yβ yk : J → ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (dotProduct xβ (M.mulVec yβ),dotProduct xk (M.mulVec yk),
    dotProduct v (M.mulVec yβ),dotProduct xk (M.mulVec yβ))

theorem g9_slice_matrix_0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ) (k : Fin c)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    dotProduct x ((g9SliceMatrix0245 w k).mulVec y) = g9SliceEval0005 w k x y := by
  simp only [dotProduct,Matrix.mulVec,g9SliceMatrix0245,g9SliceEval0005,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem g9_slice_matrix_transpose_0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ) (k : Fin c)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    dotProduct y ((g9SliceMatrix0245 w k)ᵀ.mulVec x) = g9SliceEval0005 w k x y := by
  rw [Matrix.dotProduct_transpose_mulVec,g9_slice_matrix_0245]

/-- Read both sets of four normalized G2 rows from one physical
δ=0 conormal. A coupled eP+eQ crossing becomes one separate P test
only because the Q owner radical actually vanishes on its retained
label (and symmetrically for Q). -/
theorem g9_actual_g2_rows_of_moved_zero0245 {a b c r : ℕ} {S B : Type*}
    [Fintype S] [Fintype B]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r) (t : B) (k : Fin r) (p q : S)
    (hx : x (moves t).label = x (moves t).leftOwner)
    (hy : y (moves t).label = y (moves t).rightOwner)
    (hp₁ : (picks p).earlier = (moves t).label) (hp₂ : (picks p).later = k)
    (hp₃ : (picks p).reverse = true)
    (hq₁ : (picks q).earlier = (moves t).label) (hq₂ : (picks q).later = k)
    (hq₃ : (picks q).reverse = false)
    (hExtra : extra (moves t).label =
        Pi.single (group (moves t).leftOwner) 1 + Pi.single (group (moves t).rightOwner) 1)
    (w : TensorIndex a b c → ℂ)
    (hw : (g9MovedZero0245 x y group extra order picks moves)ᵀ.mulVec w = 0) :
    let m := moves t
    let P := g9SliceMatrix0245 w (group m.leftOwner)
    let Q := g9SliceMatrix0245 w (group m.rightOwner)
    g2MatrixRows0245 P (x m.rightOwner) m.dx (x k) (y m.rightOwner) (y k) = 0 ∧
      g2MatrixRows0245 Qᵀ (y m.leftOwner) m.dy (y k) (x m.leftOwner) (x k) = 0 := by
  classical
  let s := moves t
  let P := group s.leftOwner
  let Q := group s.rightOwner
  have hOrd : (tangentMatrix x y (g9AxisBase0245 group))ᵀ.mulVec w = 0 := by
    funext j
    exact congrFun hw (.inl (.inl j))
  have H := g9_axis_owner_ordinary0245 x y group w hOrd
  have hPL := congrFun hw (.inr (t,false))
  change (∑ u : TensorIndex a b c,
    s.dx u.1 * y s.label u.2.1 * (Pi.single P 1 : Fin c → ℂ) u.2.2 * w u) = 0 at hPL
  rw [g9_axis_product_dual0245,hy] at hPL
  have hQR := congrFun hw (.inr (t,true))
  change (∑ u : TensorIndex a b c,
    x s.label u.1 * s.dy u.2.1 * (Pi.single Q 1 : Fin c → ℂ) u.2.2 * w u) = 0 at hQR
  rw [g9_axis_product_dual0245,hx] at hQR
  have hPc := congrFun hw (.inl (.inr p))
  change (∑ u : TensorIndex a b c,
    g9WeightedFactor2342 x y (picks p) u.1 u.2.1 * extra (picks p).earlier u.2.2 * w u) = 0 at hPc
  rw [g9_physical_shared_bridge0245 x y extra (picks p) w P Q (hp₁.symm ▸ hExtra)] at hPc
  simp only [hp₃,if_true,hp₁,hp₂,hy] at hPc
  rw [g9_right_owner_slice_zero0245 w Q _ (H.1 s.rightOwner).1,add_zero] at hPc
  have hQc := congrFun hw (.inl (.inr q))
  change (∑ u : TensorIndex a b c,
    g9WeightedFactor2342 x y (picks q) u.1 u.2.1 * extra (picks q).earlier u.2.2 * w u) = 0 at hQc
  rw [g9_physical_shared_bridge0245 x y extra (picks q) w P Q (hq₁.symm ▸ hExtra)] at hQc
  simp only [hq₃,Bool.false_eq_true,if_false,hq₁,hq₂,hx] at hQc
  rw [g9_left_owner_slice_zero0245 w P _ (H.1 s.leftOwner).2,zero_add] at hQc
  change g2MatrixRows0245 (g9SliceMatrix0245 w P) (x s.rightOwner) s.dx (x k)
    (y s.rightOwner) (y k)=0 ∧
    g2MatrixRows0245 (g9SliceMatrix0245 w Q)ᵀ (y s.leftOwner) s.dy (y k)
      (x s.leftOwner) (x k)=0
  constructor
  · simp only [g2MatrixRows0245,g9_slice_matrix_0245]
    rw [H.2 s.rightOwner P,H.2 k P,hPL,hPc]
    rfl
  · simp only [g2MatrixRows0245,g9_slice_matrix_transpose_0245]
    rw [H.2 s.leftOwner Q,H.2 k Q,hQR,hQc]
    rfl

#print axioms g9_actual_g2_rows_of_moved_zero0245
end
end RectangularH3.ThirdG9
