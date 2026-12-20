import SharedSpineFullMultibatchLiteral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.SharedSpine
open Matrix Function Module

theorem shiftBlock_pencil_annihilator
    {K : Type} [Field K] {n : ℕ} (lam : K)
    (φ : (Fin (n+2) → K) →ₗ[K] K) :
    (∀ y, φ ((blockFp n) y - lam • (blockF0 n) y) = 0) ↔
      ∃ c : K, ∀ j : Fin (n+2), φ (Pi.single j 1) = c * lam ^ j.val := by
  classical
  constructor
  · intro h
    refine ⟨φ (Pi.single 0 1),?_⟩
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i hi =>
      have hz := h (Pi.single i 1)
      simp only [blockF0,blockFp,Fintype.linearCombination_apply_single,one_smul,map_sub,map_smul,
        smul_eq_mul,sub_eq_zero] at hz
      rw [hz,hi,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
  · rintro ⟨c,hc⟩
    let L := φ.comp (blockFp n - lam • blockF0 n)
    have hL : L = 0 := by
      apply LinearMap.pi_ext
      intro j r
      change φ ((blockFp n) (Pi.single j r) - lam • (blockF0 n) (Pi.single j r)) = 0
      simp only [blockF0,blockFp,Fintype.linearCombination_apply_single,map_sub,map_smul,
        smul_eq_mul,hc,Fin.val_succ,Fin.val_castSucc,pow_succ]
      ring
    intro y
    exact congrFun (congrArg (fun f : (Fin (n+1) → K) →ₗ[K] K => ⇑f) hL) y

set_option maxHeartbeats 500000 in
theorem shiftBlock_vandermonde_with_last
    {K : Type} [Field K] {h t : ℕ} (lam : Fin t → K)
    (hlam : Injective lam) (ht : t < h) :
    LinearIndependent K (fun i : Option (Fin t) => i.elim (Pi.single (⟨h-1,by omega⟩ : Fin h) 1)
      (fun i (j : Fin h) => lam i ^ j.val)) := by
  classical
  let rows : Fin t → Fin h → K := fun i j => lam i ^ j.val
  let e : Fin t → Fin h := Fin.castLE ht.le
  let F : (Fin h → K) →ₗ[K] (Fin t → K) := LinearMap.funLeft K K e
  have hV : IsUnit (Matrix.vandermonde lam) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hlam))
  have hi : LinearIndependent K rows := by
    apply LinearIndependent.of_comp F
    exact Matrix.linearIndependent_rows_of_isUnit hV
  have hn : Pi.single (⟨h-1,by omega⟩ : Fin h) (1 : K) ∉ Submodule.span K (Set.range rows) := by
    intro hm
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    have hc0 : ∑ i, c i • ((Matrix.vandermonde lam).row i) = 0 := by
      calc
        _ = F (∑ i, c i • rows i) := by simp only [map_sum,map_smul]; rfl
        _ = 0 := by
          rw [hc]
          funext j
          have hj : e j ≠ (⟨h-1,by omega⟩ : Fin h) := by
            intro he
            have ht' := congrArg Fin.val he
            change j.val = h-1 at ht'
            have := j.isLt
            omega
          simp [F,LinearMap.funLeft_apply,hj]
    have hzero := (Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_isUnit hV)) c hc0
    have hc' := congrFun hc (⟨h-1,by omega⟩ : Fin h)
    simp [hzero] at hc'
  exact linearIndependent_option.mpr ⟨hi,hn⟩
#print axioms shiftBlock_pencil_annihilator
#print axioms shiftBlock_vandermonde_with_last
end RectangularH3.SharedSpine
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
