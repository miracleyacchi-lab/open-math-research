import CenteredReverseStep113

/-! Reverse processing of the exterior donors of one receiving block.
An index step follows the already chosen successor, and its earlier
rows remain in the receiver stack. -/
namespace RectangularH3.Centered
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] {b k : ℕ}
variable (Q : Matrix (Fin b) (Fin k) ℂ)
variable (m : ℕ → ℕ) (n : ℕ → ι → ℕ)

def reverseLoads114 : ℕ → ι → ℕ
  | 0 => fun _ => 0
  | j+1 => fun i => reverseLoads114 j i + n j i

structure ReverseState114 (j : ℕ) where
  raw : Matrix (Fin (m j)) (Fin b) ℂ
  rawRank : Function.Surjective raw.mulVec
  far : Packet.farRank (raw * Q)
  rows : ∀ i, Matrix (Fin (reverseLoads114 n j i)) (Fin k) ℂ
  ranks : ∀ i, Function.Surjective (rows i).mulVec

theorem reverse_chain114 (N : ℕ)
    (base : ReverseState114 Q m n 0)
    (width : ∀ j < N, k ≤ m j)
    (cap : ∀ j < N, ∀ i, reverseLoads114 n j i + n j i ≤ k)
    (data : ∀ j < N, ∀ U : ReverseState114 Q m n j,
      ∃ (Y₀ : Matrix (Fin (m (j+1))) (Fin b) ℂ)
        (C : Matrix (Fin (m (j+1))) (Fin b) ℂ →
          ∀ i, Matrix (Fin (n j i)) (Fin (m (j+1))) ℂ),
        Function.Surjective Y₀.mulVec ∧
        ∀ F : Matrix (Fin b) (Fin b) ℂ, (∀ v : Fin b → ℂ, vecMul v F = 0 ↔
          ∃ w : Fin (m j) → ℂ, vecMul w U.raw = v) →
          ∀ i, Function.Surjective (C (Y₀ * F) i).mulVec) :
    ∃ S : ∀ j : Fin (N+1), ReverseState114 Q m n j.val,
      S ⟨0,by omega⟩ = base ∧
      ∀ j : Fin N, ∃ (F : Matrix (Fin b) (Fin b) ℂ)
        (Y₀ : Matrix (Fin (m (j.val+1))) (Fin b) ℂ)
        (C : Matrix (Fin (m (j.val+1))) (Fin b) ℂ →
          ∀ i, Matrix (Fin (n j.val i)) (Fin (m (j.val+1))) ℂ),
        (∀ v : Fin b → ℂ, vecMul v F = 0 ↔
          ∃ w : Fin (m j.val) → ℂ, vecMul w (S j.castSucc).raw = v) ∧
        (S j.succ).raw * F = Y₀ * F ∧
        ∀ i,
          let Y : Matrix (Fin (m (j.val+1))) (Fin b) ℂ := (S j.succ).raw
          (S j.succ).rows i =
          (Packet.stackRows ((S j.castSucc).rows i)
            (C (Y * F) i * (Y * Q))).submatrix
              finSumFinEquiv.symm id := by
  classical
  have step (j : ℕ) (hj : j < N) (S : ReverseState114 Q m n j) :
      ∃ T : ReverseState114 Q m n (j+1),
        ∃ (F : Matrix (Fin b) (Fin b) ℂ)
          (Y₀ : Matrix (Fin (m (j+1))) (Fin b) ℂ)
          (C : Matrix (Fin (m (j+1))) (Fin b) ℂ →
            ∀ i, Matrix (Fin (n j i)) (Fin (m (j+1))) ℂ),
          (∀ v : Fin b → ℂ, vecMul v F = 0 ↔
            ∃ w : Fin (m j) → ℂ, vecMul w S.raw = v) ∧
          T.raw * F = Y₀ * F ∧
          ∀ i, T.rows i =
            (Packet.stackRows (S.rows i)
              (C (T.raw * F) i * (T.raw * Q))).submatrix finSumFinEquiv.symm id := by
    obtain ⟨Y₀,C,hY₀,hC⟩ := data j hj S
    obtain ⟨F,Y,hker,hkeep,hraw,hfar,_,hslots⟩ :=
      reverse_actual_step113 Q S.raw S.rawRank S.far (width j hj)
        Y₀ hY₀ S.rows S.ranks (cap j hj) C hC
    let A (i : ι) : Matrix (Fin (reverseLoads114 n j i + n j i)) (Fin k) ℂ :=
      (Packet.stackRows (S.rows i) (C (Y * F) i * (Y * Q))).submatrix finSumFinEquiv.symm id
    have ha (i : ι) : Function.Surjective (A i).mulVec := by
      intro z
      obtain ⟨u,hu⟩ := hslots i (z ∘ finSumFinEquiv)
      refine ⟨u,funext fun r => ?_⟩
      have he := congrFun hu (finSumFinEquiv.symm r)
      simpa only [A, Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply, id_eq,
        Function.comp_apply, Equiv.apply_symm_apply] using he
    exact ⟨⟨Y,hraw,hfar,A,ha⟩,F,Y₀,C,hker,hkeep,fun _ => rfl⟩
  let S : (j : ℕ) → j ≤ N → ReverseState114 Q m n j :=
    Nat.rec (motive := fun j => j ≤ N → ReverseState114 Q m n j)
      (fun _ => base)
      (fun j prior hj => (step j (by omega) (prior (by omega))).choose)
  refine ⟨fun j => S j.val (by have := j.isLt; omega),rfl,?_⟩
  intro j
  exact (step j.val j.isLt (S j.val (Nat.le_of_lt j.isLt))).choose_spec

#print axioms reverse_chain114
end
end RectangularH3.Centered
