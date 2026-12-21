import ThirdG9OriginalSliceEquations0005

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix
open scoped BigOperators

def g9SliceOwnerZero0245 {a b c : ℕ}
    (w : TensorIndex a b c → ℂ) (k : Fin c) (x : Fin a → ℂ) (y : Fin b → ℂ) : Prop :=
  (∀ i, ∑ j, y j*w (i,j,k) = 0) ∧ (∀ j, ∑ i, x i*w (i,j,k) = 0)

private theorem sum_axis0005 {c : ℕ} (k : Fin c) (v : Fin c → ℂ) (a : ℂ) :
    (∑ h, a*(Pi.single k 1 : Fin c → ℂ) h * v h) = a*v k := by
  classical
  simp only [Pi.single_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem g9_axis_product_dual0245 {a b c : ℕ} (w : TensorIndex a b c → ℂ)
    (k : Fin c) (x : Fin a → ℂ) (y : Fin b → ℂ) :
    (∑ u : TensorIndex a b c, x u.1*y u.2.1*(Pi.single k 1 : Fin c → ℂ) u.2.2*w u) =
      g9SliceEval0005 w k x y := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,g9SliceEval0005]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact sum_axis0005 k (fun q => w (i,j,q)) (x i*y j)

/-- The three exact old-arm equations on original axes. Reduce the two
Kronecker selectors separately, rather than unfolding the whole matrix. -/
theorem g9_axis_owner_ordinary0245 {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (w : TensorIndex a b c → ℂ)
    (h : (tangentMatrix x y (fun t => Pi.single (group t) 1))ᵀ.mulVec w = 0) :
    (∀ t, g9SliceOwnerZero0245 w (group t) (x t) (y t)) ∧
      ∀ t k, g9SliceEval0005 w k (x t) (y t) = 0 := by
  classical
  constructor
  · intro t
    constructor
    · intro i
      have hh := congrFun h (t,Sum.inl i)
      change (∑ u : TensorIndex a b c,
        (if i=u.1 then y t u.2.1 * (Pi.single (group t) 1 : Fin c → ℂ) u.2.2 else 0)*w u) = 0 at hh
      rw [Fintype.sum_prod_type] at hh
      simp only [Fintype.sum_prod_type,ite_mul,zero_mul] at hh
      have hj (p : Fin a) (j : Fin b) :
          (∑ k, if i=p then y t j*(Pi.single (group t) 1 : Fin c → ℂ) k*w (p,j,k) else 0) =
            if i=p then y t j*w (p,j,group t) else 0 := by
        by_cases hi : i=p
        · simp only [hi,if_true]
          exact sum_axis0005 (group t) (fun k => w (p,j,k)) (y t j)
        · simp only [hi,if_false,Finset.sum_const_zero]
      simp_rw [hj] at hh
      have hi (p : Fin a) : (∑ j, if i=p then y t j*w (p,j,group t) else 0) =
          if i=p then ∑ j, y t j*w (p,j,group t) else 0 := by
        by_cases hp : i=p <;> simp only [hp,if_true,if_false,Finset.sum_const_zero]
      simp_rw [hi] at hh
      simpa only [Fintype.sum_ite_eq] using hh
    · intro j
      have hh := congrFun h (t,Sum.inr (Sum.inl j))
      change (∑ u : TensorIndex a b c,
        (if j=u.2.1 then x t u.1 * (Pi.single (group t) 1 : Fin c → ℂ) u.2.2 else 0)*w u) = 0 at hh
      rw [Fintype.sum_prod_type] at hh
      simp only [Fintype.sum_prod_type,ite_mul,zero_mul] at hh
      have hj (i : Fin a) (q : Fin b) :
          (∑ k, if j=q then x t i*(Pi.single (group t) 1 : Fin c → ℂ) k*w (i,q,k) else 0) =
            if j=q then x t i*w (i,q,group t) else 0 := by
        by_cases hi : j=q
        · simp only [hi,if_true]
          exact sum_axis0005 (group t) (fun k => w (i,q,k)) (x t i)
        · simp only [hi,if_false,Finset.sum_const_zero]
      simp_rw [hj] at hh
      simpa only [Fintype.sum_ite_eq] using hh
  · intro t k
    have hh := congrFun h (t,Sum.inr (Sum.inr k))
    change (∑ u : TensorIndex a b c, (if k=u.2.2 then x t u.1*y t u.2.1 else 0)*w u) = 0 at hh
    have he (u : TensorIndex a b c) :
        (if k=u.2.2 then x t u.1*y t u.2.1 else 0)*w u =
          x t u.1*y t u.2.1*(Pi.single k 1 : Fin c → ℂ) u.2.2*w u := by
      by_cases hu : k=u.2.2 <;> simp [hu,eq_comm]
    simp_rw [he] at hh
    rw [g9_axis_product_dual0245] at hh
    exact hh

#print axioms g9_axis_product_dual0245
#print axioms g9_axis_owner_ordinary0245
end
end RectangularH3.ThirdG9
