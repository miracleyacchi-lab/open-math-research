import CoreFanMotionLiteralWord318
import CoreFanMotionPhysicalAnnihilator322
import CoreFanMotionPhysicalCurve320

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

/-- A rational conormal readout from the actual fixed-pair Gale arc
satisfies every literal Jacobian row on its own marked configuration. -/
theorem literal_kernel_of_fixed_gale_word323 {a b c r : ℕ} {H : Type*}
    [Fintype H] (s : H ⊕ Fin c ≃ Fin r)
    {D : H ⊕ Fin c → Type*} [∀ i, Fintype (D i)]
    (m : Mark293 a b c r)
    (B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ)
    (f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hDesc : T*(Matrix.of m.z).transpose=(pairValues B f).submatrix _root_.id s.symm)
    (hRead : T=(pairValues B f).submatrix _root_.id Sum.inr)
    (hx : ∀ i j v, ∑ k, m.y (s i) k * B i v (j,k)=0)
    (hy : ∀ i k v, ∑ j, m.x (s i) j * B i v (j,k)=0)
    (hr : ∀ i (v : D i) l,
      ∑ p : Fin a × Fin b, (m.x l p.1*m.y l p.2)*B i v p=0) :
    literalJac293 m *ᵥ (fun q => T q.1 q.2)=0 := by
  apply literal_kernel_of_descended_word318 m T ((pairValues B f).submatrix _root_.id s.symm) hDesc
  · intro i j
    have hh := actual_pair_column_test322 B f (s.symm i)
      (fun p => if p.1=j then m.y i p.2 else 0) (fun z => by
        classical
        have h := hx (s.symm i) j z
        rw [s.apply_symm_apply] at h
        simp [Fintype.sum_prod_type,ite_mul] at *
        exact h)
    classical
    simpa [Fintype.sum_prod_type,ite_mul] using hh
  · intro i k
    have hh := actual_pair_column_test322 B f (s.symm i)
      (fun p => if p.2=k then m.x i p.1 else 0) (fun z => by
        classical
        have h := hy (s.symm i) k z
        rw [s.apply_symm_apply] at h
        simp [Fintype.sum_prod_type,ite_mul] at *
        exact h)
    classical
    simpa [Fintype.sum_prod_type,ite_mul] using hh
  · intro i l
    rw [hRead]
    exact actual_pair_column_test322 B f (.inr l) (fun p => m.x i p.1*m.y i p.2)
      (fun z => hr _ z i)

/-- A rational conormal readout from the actual fixed-pair Gale arc
satisfies every literal Jacobian row on its own marked configuration. -/
theorem literal_kernel_restored_gale_word323 {a b c r : ℕ} {H : Type*}
    [Fintype H] (s : H ⊕ Fin c ≃ Fin r)
    {D : H ⊕ Fin c → Type*} [∀ i, Fintype (D i)]
    (m : Mark293 a b c r)
    (B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ)
    (f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hDesc : T*(Matrix.of m.z).transpose=(pairValues B f).submatrix _root_.id s.symm)
    (S : Matrix (Fin c) (Fin c) ℂ) (hS : IsUnit S.det)
    (hRead : T*S=(pairValues B f).submatrix _root_.id Sum.inr)
    (hx : ∀ i j v, ∑ k, m.y (s i) k * B i v (j,k)=0)
    (hy : ∀ i k v, ∑ j, m.x (s i) j * B i v (j,k)=0)
    (hr : ∀ i (v : D i) l,
      ∑ p : Fin a × Fin b, (m.x l p.1*m.y l p.2)*B i v p=0) :
    literalJac293 m *ᵥ (fun q => T q.1 q.2)=0 := by
  apply literal_kernel_of_descended_word318 m T ((pairValues B f).submatrix _root_.id s.symm) hDesc
  · intro i j
    have hh := actual_pair_column_test322 B f (s.symm i)
      (fun p => if p.1=j then m.y i p.2 else 0) (fun z => by
        classical
        have h := hx (s.symm i) j z
        rw [s.apply_symm_apply] at h
        simp [Fintype.sum_prod_type,ite_mul] at *
        exact h)
    classical
    simpa [Fintype.sum_prod_type,ite_mul] using hh
  · intro i k
    have hh := actual_pair_column_test322 B f (s.symm i)
      (fun p => if p.2=k then m.x i p.1 else 0) (fun z => by
        classical
        have h := hy (s.symm i) k z
        rw [s.apply_symm_apply] at h
        simp [Fintype.sum_prod_type,ite_mul] at *
        exact h)
    classical
    simpa [Fintype.sum_prod_type,ite_mul] using hh
  · intro i l
    let L : Matrix Unit (Fin a × Fin b) ℂ :=
      Matrix.of fun _ p => m.x i p.1*m.y i p.2
    have hh : L*(T*S)=0 := by
      rw [hRead]
      apply Matrix.ext
      intro z j
      change (∑ p, (m.x i p.1*m.y i p.2)*(pairValues B f) p (.inr j))=0
      exact actual_pair_column_test322 B f (.inr j)
        (fun p => m.x i p.1*m.y i p.2) (fun v => hr _ v i)
    have hz : L*T=0 := by
      calc
        L*T = ((L*T)*S)*S⁻¹ := (Matrix.mul_nonsing_inv_cancel_right S (L*T) hS).symm
        _ = 0 := by rw [Matrix.mul_assoc L T S,hh,Matrix.zero_mul]
    exact congrFun (congrFun hz ()) l

#print axioms literal_kernel_of_fixed_gale_word323
#print axioms literal_kernel_restored_gale_word323
end
end RectangularH3.FortyEight.SmallWide
