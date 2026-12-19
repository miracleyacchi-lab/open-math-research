import CoreFanMotionSeedOpen342

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

/-- Every local pair equation and every radial constraint on a literal
conormal are obtained by evaluation on an original Jacobian row. -/
theorem literal_seed_pair_tests343 {a b c r : ℕ} (m : Mark293 a b c r)
    (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0) :
    let F := C*(Matrix.of m.z).transpose
    (∀ i j, ∑ k, m.y i k * F (j,k) i=0) ∧
    (∀ i k, ∑ j, m.x i j * F (j,k) i=0) ∧
    (∀ i l, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*C p l=0) := by
  classical
  dsimp only
  have row₁ (i : Fin r) (j : Fin a) :
      (literalJac293 m *ᵥ (fun q => C q.1 q.2)) (i,.inl j) =
        ∑ k, m.y i k * (C*(Matrix.of m.z).transpose) (j,k) i := by
    simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul]
    rw [Finset.sum_eq_single j]
    · simp only [if_true]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply,Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have row₂ (i : Fin r) (k : Fin b) :
      (literalJac293 m *ᵥ (fun q => C q.1 q.2)) (i,.inr (.inl k)) =
        ∑ j, m.x i j * (C*(Matrix.of m.z).transpose) (j,k) i := by
    simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k]
    · simp only [if_true, Matrix.mul_apply, Finset.mul_sum, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    · intro k' _ hk'
      simp [Ne.symm hk']
    · simp
  have row₃ (i : Fin r) (l : Fin c) :
      (literalJac293 m *ᵥ (fun q => C q.1 q.2)) (i,.inr (.inr l)) =
        ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*C p l := by
    simp only [Matrix.mulVec,dotProduct,literalJac293,Matrix.of_apply,Fintype.sum_prod_type,
      ite_mul,zero_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      simp [Ne.symm hl']
    · simp
  exact ⟨fun i j => (row₁ i j).symm.trans (congrFun h _),
    fun i k => (row₂ i k).symm.trans (congrFun h _),
    fun i l => (row₃ i l).symm.trans (congrFun h _)⟩

def seedPairTest343 {V : Type*} [Fintype V] (w : V → ℂ) : (V → ℂ) →ₗ[ℂ] ℂ :=
  ∑ v, w v • LinearMap.proj v

theorem seedPairTest_apply343 {V : Type*} [Fintype V] (w z : V → ℂ) :
    seedPairTest343 w z=∑ v, w v*z v := by
  simp [seedPairTest343,LinearMap.sum_apply,smul_eq_mul]

/-- All tests required by the physical motion, fixed on the literal pairs. -/
def seedPairSpace343 {a b c r : ℕ} (m : Mark293 a b c r) (i : Fin r) :
    Submodule ℂ (Fin a × Fin b → ℂ) := by
  classical
  exact (⨅ j : Fin a, LinearMap.ker (seedPairTest343
      (fun p => if p.1=j then m.y i p.2 else 0))) ⊓
    (⨅ k : Fin b, LinearMap.ker (seedPairTest343
      (fun p => if p.2=k then m.x i p.1 else 0))) ⊓
    (⨅ t : Fin r, LinearMap.ker (seedPairTest343 (fun p => m.x t p.1*m.y t p.2)))

theorem mem_seedPairSpace343 {a b c r : ℕ} (m : Mark293 a b c r) (i : Fin r)
    (v : Fin a × Fin b → ℂ) :
    v ∈ seedPairSpace343 m i ↔ (∀ j, ∑ k, m.y i k * v (j,k)=0) ∧
      (∀ k, ∑ j, m.x i j * v (j,k)=0) ∧
      (∀ t, ∑ p : Fin a × Fin b, m.x t p.1*m.y t p.2*v p=0) := by
  classical
  simp only [seedPairSpace343, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    seedPairTest_apply343, Fintype.sum_prod_type, ite_mul, zero_mul]
  constructor
  · rintro ⟨⟨hx,hy⟩,hr⟩
    refine ⟨?_,?_,hr⟩
    · intro j
      simpa using hx j
    · intro k
      simpa using hy k
  · rintro ⟨hx,hy,hr⟩
    refine ⟨⟨?_,?_⟩,hr⟩
    · intro j
      simpa using hx j
    · intro k
      simpa using hy k

theorem literal_seed_readout_mem343 {a b c r : ℕ} {H : Type*}
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (C : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h : literalJac293 m *ᵥ (fun q => C q.1 q.2)=0)
    (i : H ⊕ Fin c) :
    (C * literalThird343 s m).col i ∈ seedPairSpace343 m (s i) := by
  have ⟨hx,hy,hr⟩ := literal_seed_pair_tests343 m C h
  let F := C*(Matrix.of m.z).transpose
  have hc (p : Fin a × Fin b) : (C * literalThird343 s m).col i p = F p (s i) := rfl
  rw [mem_seedPairSpace343]
  simp only [hc]
  refine ⟨hx _,hy _,fun t => ?_⟩
  change ∑ p : Fin a × Fin b, m.x t p.1 * m.y t p.2 * F p (s i) = 0
  simp only [F, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hterm (l : Fin c) :
      (∑ p : Fin a × Fin b, m.x t p.1*m.y t p.2*C p l*m.z (s i) l)=0 := by
    rw [← Finset.sum_mul,hr t l,zero_mul]
  simp only [hterm, Finset.sum_const_zero]

#print axioms literal_seed_pair_tests343
#print axioms literal_seed_readout_mem343
end
end RectangularH3.FortyEight.SmallWide

