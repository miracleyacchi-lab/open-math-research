import SharedSpineShiftBlockPencil1616

namespace RectangularH3.SharedSpine
open Module LinearMap

abbrev BatchCoreInput (K : Type) {D : Type} (n : D → ℕ) := (g : D) → Fin (n g+1) → K
abbrev BatchCoreOutput (K : Type) {D : Type} (n : D → ℕ) := (g : D) → Fin (n g+2) → K

noncomputable def batchCoreF0 {K D : Type} [Field K] (n : D → ℕ) :
    BatchCoreInput K n →ₗ[K] BatchCoreOutput K n :=
  LinearMap.pi (fun g => (blockF0 (n g)).comp (LinearMap.proj g))
noncomputable def batchCoreFp {K D : Type} [Field K] (n : D → ℕ) :
    BatchCoreInput K n →ₗ[K] BatchCoreOutput K n :=
  LinearMap.pi (fun g => (blockFp (n g)).comp (LinearMap.proj g))

noncomputable def batchLiteralCovector {K D : Type} [Field K] (n : D → ℕ) (lam : K)
    (g : D) : Dual K (BatchCoreOutput K n) :=
  (Fintype.linearCombination K (fun j : Fin (n g+2) => lam ^ j.val)).comp (LinearMap.proj g)

theorem batch_core_single_pencil {K D : Type} [Field K] [DecidableEq D]
    (n : D → ℕ) (lam : K) (g : D) (y : Fin (n g+1) → K) :
    batchCoreFp n (Pi.single g y) - lam • batchCoreF0 n (Pi.single g y) =
      Pi.single g (blockFp (n g) y - lam • blockF0 (n g) y) := by
  funext g'
  by_cases hg : g'=g
  · subst g'; simp [batchCoreFp,batchCoreF0,Pi.single_eq_same]
  · simp [batchCoreFp,batchCoreF0,Pi.single_eq_of_ne hg]

theorem batch_first_pencil_annihilator_exact
    {K D : Type} [Field K] [Fintype D] [DecidableEq D] (n : D → ℕ) (lam : K)
    (φ : Dual K (BatchCoreOutput K n)) :
    (∀ y, φ (batchCoreFp n y - lam • batchCoreF0 n y) = 0) ↔
      φ ∈ Submodule.span K (Set.range (batchLiteralCovector n lam)) := by
  classical
  constructor
  · intro hp
    have hh (g : D) : ∀ y, (φ.comp (LinearMap.single K (fun d => Fin (n d+2) → K) g))
        (blockFp (n g) y - lam • blockF0 (n g) y) = 0 := by
      intro y
      have hy := hp (Pi.single g y)
      rw [batch_core_single_pencil] at hy
      exact hy
    choose c hc using fun g => (shiftBlock_pencil_annihilator lam
      (φ.comp (LinearMap.single K (fun d => Fin (n d+2) → K) g))).mp (hh g)
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨c,?_⟩
    apply LinearMap.pi_ext
    intro g f
    have hφ : (φ.comp (LinearMap.single K (fun d => Fin (n d+2) → K) g)) =
        c g • Fintype.linearCombination K (fun j : Fin (n g+2) => lam ^ j.val) := by
      apply LinearMap.pi_ext
      intro j z
      have hz : (Pi.single j z : Fin (n g+2) → K) = z • Pi.single j 1 := by
        funext i
        by_cases hi : i=j <;> simp [hi,smul_eq_mul]
      rw [hz,map_smul,map_smul,hc]
      simp [Fintype.linearCombination_apply_single,smul_eq_mul,mul_comm]
    have he := congrFun (congrArg
      (fun L : (Fin (n g+2) → K) →ₗ[K] K => ⇑L) hφ) f
    rw [LinearMap.comp_apply] at he
    change φ (Pi.single g f) = _ at he
    rw [he]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,batchLiteralCovector,
      LinearMap.comp_apply,LinearMap.proj_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hi
      exact (hi (Finset.mem_univ g)).elim
  · intro hφ
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hφ
    intro y
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro g _
    have hg : (Fintype.linearCombination K (fun j : Fin (n g+2) => lam ^ j.val))
        (blockFp (n g) (y g) - lam • blockF0 (n g) (y g)) = 0 := by
      apply (shiftBlock_pencil_annihilator lam _).mpr
      exact ⟨1,fun j => by simp [Fintype.linearCombination_apply_single]⟩
    change c g • (Fintype.linearCombination K (fun j : Fin (n g+2) => lam ^ j.val))
        (blockFp (n g) (y g) - lam • blockF0 (n g) (y g)) = 0
    rw [hg,smul_zero]
#print axioms batch_first_pencil_annihilator_exact
end RectangularH3.SharedSpine
