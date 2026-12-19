import CoreFanFullStationaryIncidence359
import CoreFanContactHessian340

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section

def pairMotion362 {a b c r : ℕ} (v : Mark293 a b c r) (i : Fin r) :
    PairArm300 a b → ℂ := Sum.elim (v.x i) (v.y i)

def literalPairMatrix362 {a b c r : ℕ} (m : Mark293 a b c r) (i : Fin r) :
    Matrix (Fin a × Fin b) (PairArm300 a b) ℂ :=
  (pairPoly300 i).map (MvPolynomial.eval (literalMarkPack294 m))

def literalHessMatrix362 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) :
    Matrix (PairArm300 a b) (PairArm300 a b) ℂ :=
  (hessianPoly300 i (fun p => MvPolynomial.C (T p.1 p.2))).map
    (MvPolynomial.eval (literalMarkPack294 m))

theorem literal_pair_read362 {a b c r : ℕ} (m : Mark293 a b c r) (i : Fin r)
    (w : PairArm300 a b → ℂ) (p : Fin a × Fin b) :
    (literalPairMatrix362 m i *ᵥ w) p =
      w (.inl p.1)*m.y i p.2+m.x i p.1*w (.inr p.2) := by
  simpa only [literalPairMatrix362,literalMarkOf_pack294] using
    pair_tangent_eval300 i (literalMarkPack294 m) w p

set_option maxHeartbeats 1300000 in
/-- Translate the actual Hessian tests and radial equations into the precise
linearized literal Jacobian used by the stationary moving-pair arc. -/
theorem assemble_stationary_literal_jet362 {a b c r : ℕ} (m v : Mark293 a b c r)
    (T S : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hRad : ∀ i l, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*S p l=0)
    (hTop : ∀ i, T.transpose *ᵥ (literalPairMatrix362 m i *ᵥ pairMotion362 v i)=0)
    (hBot : ∀ i (w : PairArm300 a b → ℂ),
      (literalHessMatrix362 m T i *ᵥ pairMotion362 v i) ⬝ᵥ w +
      (literalPairMatrix362 m i *ᵥ w) ⬝ᵥ (T *ᵥ v.z i + S *ᵥ m.z i)=0) :
    literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2) +
      literalJac293 m *ᵥ (fun p => S p.1 p.2)=0 := by
  classical
  have hP (i : Fin r) (w : PairArm300 a b → ℂ) (p : Fin a × Fin b) :
      (literalPairMatrix362 m i *ᵥ w) p =
        w (.inl p.1)*m.y i p.2+m.x i p.1*w (.inr p.2) :=
    literal_pair_read362 m i w p
  have hH (i : Fin r) (w : PairArm300 a b → ℂ) :
      (literalHessMatrix362 m T i *ᵥ pairMotion362 v i) ⬝ᵥ w =
        ∑ j : Fin a, ∑ k : Fin b, ∑ l : Fin c,
        ((w (.inl j)*v.y i k+v.x i j*w (.inr k))*m.z i l)*T (j,k) l := by
    simpa only [literalHessMatrix362,pairMotion362,Sum.elim_inl,Sum.elim_inr,
      literalMarkPack294] using
      actual_hessian_eval340 i (literalMarkPack294 m) (fun p => T p.1 p.2) (pairMotion362 v i) w
  have hEval₁ (i : Fin r) (j : Fin a) :
      (literalHessMatrix362 m T i *ᵥ pairMotion362 v i) ⬝ᵥ (Pi.single (Sum.inl j) 1) =
        ∑ k : Fin b, ∑ l : Fin c, v.y i k*m.z i l*T (j,k) l := by
    rw [hH]
    rw [Finset.sum_eq_single j (fun j' _ hj' => by
      simp [hj']) (by simp)]
    simp
  have hEval₂ (i : Fin r) (k : Fin b) :
      (literalHessMatrix362 m T i *ᵥ pairMotion362 v i) ⬝ᵥ (Pi.single (Sum.inr k) 1) =
        ∑ j : Fin a, ∑ l : Fin c, v.x i j*m.z i l*T (j,k) l := by
    rw [hH]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k (fun k' _ hk' => by
      simp [hk']) (by simp)]
    simp
  have hP₁ (i : Fin r) (j : Fin a) (p : Fin a × Fin b) :
      (literalPairMatrix362 m i *ᵥ Pi.single (Sum.inl j) 1) p =
        if p.1=j then m.y i p.2 else 0 := by
    rw [hP]
    by_cases h : p.1=j <;> simp [h]
  have hP₂ (i : Fin r) (k : Fin b) (p : Fin a × Fin b) :
      (literalPairMatrix362 m i *ᵥ Pi.single (Sum.inr k) 1) p =
        if p.2=k then m.x i p.1 else 0 := by
    rw [hP]
    by_cases h : p.2=k <;> simp [h]
  apply literal_incidence_linearized359 m v T S
  · intro i j
    have hh := hBot i (Pi.single (Sum.inl j) 1)
    rw [hEval₁,dotProduct] at hh
    simp_rw [hP₁] at hh
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)] at hh
    simp only [if_true] at hh
    refine Eq.trans ?_ hh
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.add_apply,Matrix.mulVec,dotProduct,mul_add,Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro i k
    have hh := hBot i (Pi.single (Sum.inr k) 1)
    rw [hEval₂,dotProduct] at hh
    simp_rw [hP₂] at hh
    rw [Fintype.sum_prod_type] at hh
    refine Eq.trans ?_ hh
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
    simp only [if_true,Pi.add_apply,Matrix.mulVec,dotProduct,mul_add,Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · intro i l
    have hi := congrFun (hTop i) l
    change (∑ p : Fin a × Fin b, T p l*(literalPairMatrix362 m i *ᵥ pairMotion362 v i) p)=0 at hi
    simp_rw [hP,pairMotion362,Sum.elim_inl,Sum.elim_inr] at hi
    have hr := hRad i l
    rw [Fintype.sum_prod_type] at hi hr
    calc
      _ = (∑ j : Fin a, ∑ k : Fin b, T (j,k) l * (v.x i j*m.y i k+m.x i j*v.y i k)) +
        (∑ j : Fin a, ∑ k : Fin b, m.x i j*m.y i k*S (j,k) l) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hi,hr,add_zero]

#print axioms assemble_stationary_literal_jet362
end
end RectangularH3.FortyEight.SmallWide
