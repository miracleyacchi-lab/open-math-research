import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace RectangularH3.SharedSpine
open Module Function

abbrev ShiftBlockRaw (K : Type) (n : ℕ) :=
  (Fin (n+1) → K) × (Fin (n+1) → K) × (Fin (n+1) → K)

def blockRho {K : Type} [Field K] {n : ℕ} (ξ : Fin (n+1) → K) (j : Fin n) :=
  ξ j.succ - ξ j.castSucc

def blockTau {K : Type} [Field K] {n : ℕ} (η : Fin (n+1) → K) (j : Fin n) :=
  η j.succ - η j.castSucc

def shiftBlockOrdinary {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K) (j : Fin (n+1)) :
    ShiftBlockRaw K n :=
  (-ξ j • Pi.single j 1, -η j • Pi.single j 1, Pi.single j 1)

def shiftBlockAdjacent {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K) (j : Fin n) :
    ShiftBlockRaw K n :=
  let y : Fin (n+1) → K := blockRho ξ j • Pi.single j.castSucc 1 +
    blockTau η j • Pi.single j.succ 1
  (-ξ j.castSucc • y, -η j.succ • y, y)

def shiftBlockObserveP {K : Type} [Field K] {n : ℕ} (η : Fin (n+1) → K) (i : Fin (n+1)) :
    ShiftBlockRaw K n →ₗ[K] K where
  toFun x := x.2.1 i + η i * x.2.2 i
  map_add' x y := by simp [mul_add]; ring
  map_smul' c x := by simp [smul_eq_mul, mul_add]; ring

def shiftBlockObserveQ {K : Type} [Field K] {n : ℕ} (i : Fin (n+1)) :
    ShiftBlockRaw K n →ₗ[K] K where
  toFun x := x.2.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftBlockObserveP_ordinary {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K)
    (i j : Fin (n+1)) : shiftBlockObserveP η i (shiftBlockOrdinary ξ η j) = 0 := by
  by_cases h : i=j
  · subst i
    simp [shiftBlockObserveP,shiftBlockOrdinary,smul_eq_mul]
  · simp [shiftBlockObserveP,shiftBlockOrdinary,smul_eq_mul,h]

theorem shiftBlockObserveP_adjacent {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K)
    (i : Fin (n+1)) (j : Fin n) :
    shiftBlockObserveP η i (shiftBlockAdjacent ξ η j) =
      if i=j.castSucc then (η j.castSucc - η j.succ) * blockRho ξ j else 0 := by
  have hne : j.castSucc ≠ j.succ := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at he
    omega
  by_cases ha : i=j.castSucc
  · subst i
    simp [shiftBlockObserveP,shiftBlockAdjacent,smul_eq_mul,hne]
    ring
  · by_cases hb : i=j.succ
    · subst i
      simp [shiftBlockObserveP,shiftBlockAdjacent,smul_eq_mul,ha]
    · simp [shiftBlockObserveP,shiftBlockAdjacent,smul_eq_mul,ha,hb]

theorem shiftBlockRadials_independent {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K)
    (hξ : ∀ j : Fin n, ξ j.succ ≠ ξ j.castSucc)
    (hη : ∀ j : Fin n, η j.castSucc ≠ η j.succ) :
    LinearIndependent K (Sum.elim (shiftBlockOrdinary ξ η) (shiftBlockAdjacent ξ η)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h
  have h₁ (j : Fin n) : c (Sum.inr j) = 0 := by
    have h' := congrArg (shiftBlockObserveP η j.castSucc) h
    rw [Fintype.sum_sum_type,map_add,map_sum,map_sum,map_zero] at h'
    simp only [Sum.elim_inl,Sum.elim_inr,map_smul,smul_eq_mul,
      shiftBlockObserveP_ordinary,shiftBlockObserveP_adjacent,mul_zero,Finset.sum_const_zero,zero_add,
      Fin.castSucc_inj] at h'
    rw [Finset.sum_eq_single j] at h'
    · have hp : (η j.castSucc - η j.succ) * blockRho ξ j ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (hη j)) (sub_ne_zero.mpr (hξ j))
      have hh : c (Sum.inr j) * ((η j.castSucc - η j.succ) * blockRho ξ j) = 0 := by simpa using h'
      exact (mul_eq_zero.mp hh).resolve_right hp
    · intro i _ hn
      simp [Ne.symm hn]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  intro i
  cases i with
  | inl j =>
      have h' := congrArg (shiftBlockObserveQ j) h
      rw [Fintype.sum_sum_type,map_add,map_sum,map_sum,map_zero] at h'
      simp only [Sum.elim_inl,Sum.elim_inr,h₁,zero_smul,map_zero,Finset.sum_const_zero,add_zero,
        map_smul,smul_eq_mul] at h'
      have hQ (i : Fin (n+1)) : shiftBlockObserveQ j (shiftBlockOrdinary ξ η i) =
          if j=i then 1 else 0 := by
        change (Pi.single i 1 : Fin (n+1) → K) j = _
        rw [Pi.single_apply]
      rw [Finset.sum_eq_single j] at h'
      · simpa [hQ] using h'
      · intro i _ hn
        simp [hQ,Ne.symm hn]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
  | inr j => exact h₁ j
#print axioms shiftBlockRadials_independent
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Module Function

noncomputable def blockF0 {K : Type} [Field K] (n : ℕ) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+2) → K) :=
  Fintype.linearCombination K (fun j => Pi.single j.castSucc 1)
noncomputable def blockFp {K : Type} [Field K] (n : ℕ) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+2) → K) :=
  Fintype.linearCombination K (fun j => Pi.single j.succ 1)
def blockWeight {K : Type} [Field K] {n : ℕ} (ξ : Fin (n+1) → K) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+1) → K) where
  toFun x i := ξ i * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [smul_eq_mul]; ring
noncomputable def shiftBlockCore {K : Type} [Field K] {n : ℕ}
    (ξ η : Fin (n+1) → K) : ShiftBlockRaw K n →ₗ[K] (Fin (n+2) → K) :=
  (blockF0 n).coprod ((blockFp n).coprod
    (((blockF0 n).comp (blockWeight ξ)) + ((blockFp n).comp (blockWeight η))))

theorem blockWeight_single {K : Type} [Field K] {n : ℕ}
    (ξ : Fin (n+1) → K) (j : Fin (n+1)) :
    blockWeight ξ (Pi.single j 1) = ξ j • Pi.single j 1 := by
  funext i
  by_cases h : i=j
  · subst i
    simp [blockWeight,smul_eq_mul]
  · simp [blockWeight,smul_eq_mul,h]

theorem shiftBlockCore_rankOne {K : Type} [Field K] {n : ℕ}
    (ξ η : Fin (n+1) → K) (s t : K) (y : Fin (n+1) → K) :
    shiftBlockCore ξ η (-s • y,-t • y,y) =
      (blockF0 n) (blockWeight ξ y - s • y) +
        (blockFp n) (blockWeight η y - t • y) := by
  simp [shiftBlockCore,LinearMap.coprod_apply]
  abel

theorem shiftBlockCore_radial_ordinary {K : Type} [Field K] {n : ℕ}
    (ξ η : Fin (n+1) → K) (j : Fin (n+1)) :
    shiftBlockCore ξ η (shiftBlockOrdinary ξ η j) = 0 := by
  rw [shiftBlockOrdinary,shiftBlockCore_rankOne,blockWeight_single,blockWeight_single,sub_self,sub_self]
  simp

theorem shiftBlockCore_radial_adjacent {K : Type} [Field K] {n : ℕ}
    (ξ η : Fin (n+1) → K) (j : Fin n) :
    shiftBlockCore ξ η (shiftBlockAdjacent ξ η j) = 0 := by
  rw [shiftBlockAdjacent,shiftBlockCore_rankOne]
  simp only [map_add,map_sub,map_smul,blockWeight_single,blockF0,blockFp,
    Fintype.linearCombination_apply_single,one_smul,smul_add,smul_smul]
  have hi : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
  rw [hi]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,blockRho,blockTau]
  ring

theorem shiftBlockCore_surjective {K : Type} [Field K] {n : ℕ} (ξ η : Fin (n+1) → K) :
    Surjective (shiftBlockCore ξ η) := by
  apply LinearMap.range_eq_top.mp
  apply le_antisymm le_top
  rw [← (Pi.basisFun K (Fin (n+2))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [Pi.basisFun_apply]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · refine ⟨(0,Pi.single (Fin.last n) 1,0),?_⟩
    simp [shiftBlockCore,LinearMap.coprod_apply,blockFp,Fintype.linearCombination_apply_single]
  · refine ⟨(Pi.single i 1,0,0),?_⟩
    simp [shiftBlockCore,LinearMap.coprod_apply,blockF0,Fintype.linearCombination_apply_single]

theorem shiftBlockRadials_span_exact_kernel {K : Type} [Field K] {n : ℕ}
    (ξ η : Fin (n+1) → K)
    (hξ : ∀ j : Fin n, ξ j.succ ≠ ξ j.castSucc)
    (hη : ∀ j : Fin n, η j.castSucc ≠ η j.succ) :
    Submodule.span K (Set.range (Sum.elim (shiftBlockOrdinary ξ η) (shiftBlockAdjacent ξ η))) =
      LinearMap.ker (shiftBlockCore ξ η) := by
  let b := Sum.elim (shiftBlockOrdinary ξ η) (shiftBlockAdjacent ξ η)
  have hl : Submodule.span K (Set.range b) ≤ LinearMap.ker (shiftBlockCore ξ η) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl j => exact shiftBlockCore_radial_ordinary ξ η j
    | inr j => exact shiftBlockCore_radial_adjacent ξ η j
  apply Submodule.eq_of_le_of_finrank_le hl
  have hd := (shiftBlockCore ξ η).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (shiftBlockCore_surjective ξ η),finrank_top,Module.finrank_pi,
    Fintype.card_fin] at hd
  have hd' : (n+2)+finrank K (LinearMap.ker (shiftBlockCore ξ η)) =
      (n+1)+(n+1)+(n+1) := by
    simpa only [ShiftBlockRaw,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Nat.add_assoc] using hd
  have hb := linearIndependent_iff_card_eq_finrank_span.mp (shiftBlockRadials_independent ξ η hξ hη)
  change _ = finrank K (Submodule.span K (Set.range b)) at hb
  rw [← hb,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

#print axioms shiftBlockRadials_span_exact_kernel
end RectangularH3.SharedSpine
