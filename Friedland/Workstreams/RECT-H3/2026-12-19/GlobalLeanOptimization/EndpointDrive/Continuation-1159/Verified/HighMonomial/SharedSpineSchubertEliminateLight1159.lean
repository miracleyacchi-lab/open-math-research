import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.MvPolynomial.Funext

/-! Monomial counting for the polynomial-image obstruction. No transcendence basis. -/
namespace RectangularH3.SharedSpine
open MvPolynomial
open scoped BigOperators

private noncomputable def boxEquiv {S : Type} [Fintype S] (n : ℕ) :
    {a : S →₀ ℕ // ∀ i, a i ≤ n} ≃ (S → Fin (n+1)) := {
    toFun := fun a i => ⟨a.val i, Nat.lt_succ_of_le (a.property i)⟩
    invFun := fun b => ⟨Finsupp.equivFunOnFinite.symm (fun i => (b i).val),
      fun i => Nat.le_of_lt_succ (b i).isLt⟩
    left_inv := fun _a => Subtype.ext (Finsupp.ext fun _ => rfl)
    right_inv := fun _b => funext (fun _ => Fin.ext rfl) }

private theorem box_card {S : Type} [Fintype S] (n : ℕ) :
    Nat.card {a : S →₀ ℕ // ∀ i, a i ≤ n} = (n+1)^Fintype.card S := by
  classical
  rw [Nat.card_congr (boxEquiv n), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem polynomial_image_proper_of_card_lt_monomial_count
    {K : Type} [Field K] {S T : Type} [Fintype S] [Fintype T]
    (h : Fintype.card S < Fintype.card T) (f : T → MvPolynomial S K) :
    ∃ P : MvPolynomial T K, P ≠ 0 ∧ ∀ x : S → K, eval (fun t => eval x (f t)) P = 0 := by
  classical
  let s := Fintype.card S
  let t := Fintype.card T
  let D := Finset.univ.sup fun i => (f i).totalDegree
  let B := D*t
  let M := (B+1)^s
  let N := B*M
  let Box := {a : T →₀ ℕ // ∀ i, a i ≤ M}
  let V := restrictDegree S K N
  have hdeg (a : Box) : (aeval f (monomial a.val (1:K))).totalDegree ≤ N := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
    calc
      _ ≤ ∑ i ∈ a.val.support, totalDegree (f i ^ a.val i) := totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ a.val.support, D*M := by
        apply Finset.sum_le_sum
        intro i _
        exact (totalDegree_pow _ _).trans (Nat.mul_comm M D ▸ Nat.mul_le_mul (a.property i)
          (Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ i)))
      _ = a.val.support.card * (D*M) := by simp
      _ ≤ t * (D*M) := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ = N := by simp [N,B]; ac_rfl
  let w : Box → V := fun a =>
    ⟨aeval f (monomial a.val (1:K)), restrictTotalDegree_le_restrictDegree S K N
      ((mem_restrictTotalDegree S _ _).mpr (hdeg a))⟩
  have hbad : ∃ P : MvPolynomial T K, P ≠ 0 ∧ aeval f P = 0 := by
    by_contra hh
    have hinj : Function.Injective (aeval f : MvPolynomial T K →ₐ[K] MvPolynomial S K) := by
      intro a b hab
      apply sub_eq_zero.mp
      by_contra hne
      exact hh ⟨a-b,hne,by rw [map_sub,hab,sub_self]⟩
    have hli := ((basisMonomials T K).linearIndependent.comp
      (fun a : Box => a.val) Subtype.val_injective).map'
      (aeval f).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    have hw : LinearIndependent K w := by
      apply LinearIndependent.of_comp V.subtype
      exact hli
    let : Fintype Box := Fintype.ofEquiv (T → Fin (M+1)) (boxEquiv M).symm
    let : Fintype (↑{a : S →₀ ℕ | ∀ i, a i ≤ N}) := Fintype.ofEquiv (S → Fin (N+1)) (boxEquiv N).symm
    have hd : Module.finrank K V = (N+1)^s := by
      change Module.finrank K (restrictSupport K {a : S →₀ ℕ | ∀ i, a i ≤ N}) = _
      rw [Module.finrank_eq_card_basis (basisRestrictSupport K {a : S →₀ ℕ | ∀ i, a i ≤ N}),
        ← Nat.card_eq_fintype_card]
      exact box_card N
    let : Module.Finite K V := Module.Finite.of_basis
      (basisRestrictSupport K {a : S →₀ ℕ | ∀ i, a i ≤ N})
    have hc := hw.fintype_card_le_finrank
    rw [hd, ← Nat.card_eq_fintype_card] at hc
    have hcard : Nat.card Box = (M+1)^t := box_card M
    rw [hcard] at hc
    have hst : s < t := h
    have hpos : 0 < M := Nat.pow_pos (Nat.succ_pos _)
    have hbase : N+1 ≤ (B+1)*M := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left hpos _
    have hlt : (N+1)^s < (M+1)^t := calc
      _ ≤ ((B+1)*M)^s := Nat.pow_le_pow_left hbase _
      _ = M^(s+1) := by rw [mul_pow, pow_succ']
      _ ≤ M^t := Nat.pow_le_pow_right hpos (Nat.succ_le_of_lt h)
      _ < (M+1)^t := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    exact (not_le_of_gt hlt) hc
  obtain ⟨P,hP,hP0⟩ := hbad
  refine ⟨P,hP,?_⟩
  intro x
  have hx := congrArg (aeval x) hP0
  rw [MvPolynomial.comp_aeval_apply, map_zero] at hx
  exact hx

#print axioms polynomial_image_proper_of_card_lt_monomial_count
theorem finite_polynomial_images_proper_monomial_count
    {K : Type} [Field K] {I T : Type} [Fintype I] [Fintype T]
    {S : I → Type} [∀ i,Fintype (S i)]
    (h : ∀ i, Fintype.card (S i) < Fintype.card T)
    (f : ∀ i, T → MvPolynomial (S i) K) :
    ∃ P : MvPolynomial T K, P ≠ 0 ∧
      ∀ (i : I) (x : S i → K), eval (fun t => eval x (f i t)) P = 0 := by
  classical
  choose P hP hvan using fun i => polynomial_image_proper_of_card_lt_monomial_count (h i) (f i)
  refine ⟨∏ i,P i,Finset.prod_ne_zero_iff.mpr (fun i _ => hP i),?_⟩
  intro i x
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hvan i x)
#print axioms finite_polynomial_images_proper_monomial_count
end RectangularH3.SharedSpine
