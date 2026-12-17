import FortyEightCutLoss132
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.BigOperators

/-! The actual ordered products of cut echelon forms are independent,
provided the original low-index products are independent. Cuts need
not be in independent positions. FORTYEIGHT §3. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

abbrev LowIdx132 (n q A : ℕ) := ↥(lowChoices132 n q A)
abbrev KeptIdx132 {n q : ℕ} (A : ℕ) (lost : Fin n → Finset (Fin q)) :=
  ↥(keptChoices132 A lost)

variable {K V : Type*} [Field K] [CommRing V] [Algebra K V]
variable {n q A : ℕ}

def tupleWeight132 (j : Fin n → Fin q) : ℕ := ∑ i, (j i).val

def oldProduct132 (parent : Fin n → Fin q → V) (j : Fin n → Fin q) : V :=
  ∏ i, parent i (j i)

def cutProduct132 (parent : Fin n → Fin q → V) (coef : Fin n → Fin q → Fin q → K)
    (j : Fin n → Fin q) : V :=
  ∏ i, ∑ t, coef i (j i) t • parent i t

def cutCoeff132 (coef : Fin n → Fin q → Fin q → K)
    (j k : Fin n → Fin q) : K := ∏ i, coef i (j i) (k i)

theorem cutCoeff_weight132 (coef : Fin n → Fin q → Fin q → K)
    (htri : ∀ i j k, j < k → coef i j k = 0)
    {j k : Fin n → Fin q} (hn : cutCoeff132 coef j k ≠ 0) :
    tupleWeight132 k ≤ tupleWeight132 j ∧
      (k ≠ j → tupleWeight132 k < tupleWeight132 j) := by
  have hp (i : Fin n) : (k i).val ≤ (j i).val := by
    by_contra! h
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (htri i (j i) (k i) h))
  constructor
  · exact Finset.sum_le_sum fun i _ => hp i
  · intro h
    have hne : ∃ i, k i ≠ j i := by
      by_contra! hn'
      exact h (funext hn')
    obtain ⟨i,hi⟩ := hne
    exact Finset.sum_lt_sum (fun i _ => hp i) ⟨i,Finset.mem_univ _,
      lt_of_le_of_ne (hp i) (fun h => hi (Fin.ext h))⟩

theorem cutProduct_expand132 (parent : Fin n → Fin q → V)
    (coef : Fin n → Fin q → Fin q → K)
    (htri : ∀ i j k, j < k → coef i j k = 0)
    (j : LowIdx132 n q A) :
    cutProduct132 parent coef j.val =
      ∑ k : LowIdx132 n q A, cutCoeff132 coef j.val k.val • oldProduct132 parent k.val := by
  classical
  unfold cutProduct132
  rw [Fintype.prod_sum]
  have hs (k : Fin n → Fin q) :
      (∏ i, coef i (j.val i) (k i) • parent i (k i)) =
        cutCoeff132 coef j.val k • oldProduct132 parent k := by
    simp only [Algebra.smul_def,Finset.prod_mul_distrib,map_prod,cutCoeff132,oldProduct132]
  simp_rw [hs]
  calc
    (∑ k ∈ Finset.univ, cutCoeff132 coef j.val k • oldProduct132 parent k) =
        ∑ k ∈ lowChoices132 n q A, cutCoeff132 coef j.val k • oldProduct132 parent k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hzero : cutCoeff132 coef j.val k = 0 := by
        by_contra hn
        have hlt : tupleWeight132 j.val < A := by
          simpa only [lowChoices132,Finset.mem_filter,Finset.mem_univ,true_and,tupleWeight132] using j.property
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cutCoeff_weight132 coef htri hn).1.trans_lt hlt⟩)
      rw [hzero,zero_smul]
    _ = _ := by
      have h : (lowChoices132 n q A).attach = (Finset.univ : Finset (LowIdx132 n q A)) := by
        ext x; simp
      rw [← h]
      exact (Finset.sum_attach (lowChoices132 n q A) (fun k : Fin n → Fin q =>
        cutCoeff132 coef j.val k • oldProduct132 parent k)).symm

omit [CommRing V] [Algebra K V] in
theorem triangular_perturbation132 {W J I : Type*} [AddCommGroup W] [Module K W]
    [Fintype J] [Fintype I] (P : J → W) (e : I ↪ J) (degree : J → ℕ)
    (C : I → J → K) (hP : LinearIndependent K P)
    (hdiag : ∀ i, C i (e i) ≠ 0)
    (htri : ∀ i j, C i j ≠ 0 → j ≠ e i → degree j < degree (e i)) :
    LinearIndependent K (fun i => ∑ j, C i j • P j) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hrel i
  by_contra hi
  let supp := Finset.univ.filter (fun k => f k ≠ 0)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image supp (degree ∘ e)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hk' : f k ≠ 0 := (Finset.mem_filter.mp hk).2
  have heq : ∑ j : J, (∑ t : I, f t * C t j) • P j = 0 := by
    rw [← hrel]
    simp only [Finset.sum_smul,Finset.smul_sum,mul_smul]
    exact Finset.sum_comm
  have hz := Fintype.linearIndependent_iff.mp hP _ heq (e k)
  rw [Finset.sum_eq_single k] at hz
  · exact (mul_ne_zero hk' (hdiag k)) hz
  · intro t _ htk
    by_cases ht : f t = 0
    · rw [ht,zero_mul]
    · have ht' : t ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
      have hzero : C t (e k) = 0 := by
        by_contra hc
        exact (not_lt_of_ge (hmax t ht'))
          (htri t (e k) hc (fun h=> htk (e.injective h).symm))
      rw [hzero,mul_zero]
  · simp

/-- Arbitrarily correlated echelon bases with the advertised last
pivots suffice. Independence is only assumed for the parent products. -/
theorem cut_products_independent132 (parent : Fin n → Fin q → V)
    (lost : Fin n → Finset (Fin q)) (coef : Fin n → Fin q → Fin q → K)
    (htri : ∀ i j k, j<k → coef i j k = 0)
    (hd : ∀ i j, j ∉ lost i → coef i j j ≠ 0)
    (hP : LinearIndependent K (fun j : LowIdx132 n q A => oldProduct132 parent j.val)) :
    LinearIndependent K (fun j : KeptIdx132 A lost => cutProduct132 parent coef j.val) := by
  classical
  let e : KeptIdx132 A lost ↪ LowIdx132 n q A :=
    ⟨fun j => ⟨j.val,(Finset.mem_filter.mp j.property).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : LowIdx132 n q A => j.val) h)⟩
  have he : (fun j : KeptIdx132 A lost => cutProduct132 parent coef j.val) =
      (fun j => ∑ k : LowIdx132 n q A, cutCoeff132 coef j.val k.val • oldProduct132 parent k.val) :=
    funext (fun j => cutProduct_expand132 parent coef htri (e j))
  rw [he]
  apply triangular_perturbation132 (fun j : LowIdx132 n q A => oldProduct132 parent j.val)
    e (fun j => tupleWeight132 j.val) (fun j k => cutCoeff132 coef j.val k.val) hP
  · intro j
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i (j.val i) ((Finset.mem_filter.mp j.property).2 i))
  · intro j k h hk
    exact (cutCoeff_weight132 coef htri h).2 (fun hv => hk (Subtype.ext hv))

#print axioms cutProduct_expand132
#print axioms cut_products_independent132
end
end RectangularH3.FortyEight
