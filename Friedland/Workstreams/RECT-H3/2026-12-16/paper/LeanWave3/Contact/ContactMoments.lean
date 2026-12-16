import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Prod

namespace RectangularH3.Contact
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] {a b : ℕ}

noncomputable def moments (M : Fin a → Fin b → K) (q : K) : K[X] :=
  ∑ p : Fin a × Fin b, monomial (p.1.val + p.2.val) (q ^ p.1.val * M p.1 p.2)

theorem moments_coeff (M : Fin a → Fin b → K) (q : K) (n : ℕ) :
    (moments M q).coeff n = ∑ p : Fin a × Fin b,
      if p.1.val + p.2.val = n then q ^ p.1.val * M p.1 p.2 else 0 := by
  classical
  simp [moments,finsetSum_coeff,coeff_monomial]

theorem moments_eval (M : Fin a → Fin b → K) (q z : K) :
    (moments M q).eval z = ∑ p : Fin a × Fin b,
      (q*z)^p.1.val * z^p.2.val * M p.1 p.2 := by
  simp only [moments, eval_finsetSum,eval_monomial,pow_add,mul_pow]
  apply Finset.sum_congr rfl
  intro p _
  ac_rfl

theorem moments_antidiagonals (M : Fin a → Fin b → K) (q : K)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b)
    (T U : Finset K) (hT : a+b-1 ≤ T.card) (hU : a+b-3 ≤ U.card)
    (hUz : 0 ∉ U)
    (h₁ : ∀ z ∈ T, (moments M 1).eval z = 0)
    (hq : ∀ z ∈ U, (moments M q).eval z = 0) :
    moments M 1 = 0 ∧ moments M q = 0 := by
  classical
  have hdeg (s : K) : (moments M s).natDegree ≤ a+b-2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [moments_coeff]
    apply Finset.sum_eq_zero
    intro p _
    have hi := p.1.isLt
    have hj := p.2.isLt
    rw [if_neg (by omega)]
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T h₁
    (show (moments M 1).natDegree < T.card by have := hdeg 1; omega)
  let lo : Fin a × Fin b := (⟨0,by omega⟩,⟨0,by omega⟩)
  let hi : Fin a × Fin b := (⟨a-1,by omega⟩,⟨b-1,by omega⟩)
  have hlo (s : K) : (moments M s).coeff 0 = M lo.1 lo.2 := by
    rw [moments_coeff, Finset.sum_eq_single lo]
    · simp [lo]
    · intro p _ hn
      apply if_neg
      intro he
      apply hn
      apply Prod.ext <;> apply Fin.ext <;> change _ = 0 <;> omega
    · simp
  have hhi (s : K) : (moments M s).coeff (a+b-2) = s^hi.1.val * M hi.1 hi.2 := by
    rw [moments_coeff, Finset.sum_eq_single hi]
    · rw [if_pos]
      change a-1+(b-1) = a+b-2
      omega
    · intro p _ hn
      apply if_neg
      intro he
      have hp := p.1.isLt
      have hp' := p.2.isLt
      apply hn
      apply Prod.ext <;> apply Fin.ext
      · change _ = a-1; omega
      · change _ = b-1; omega
    · simp
  have hq0 : (moments M q).coeff 0 = 0 := by
    rw [hlo,← hlo 1,hzero,coeff_zero]
  have hqhi : (moments M q).coeff (a+b-2) = 0 := by
    have hz := hhi 1
    rw [hzero,coeff_zero,one_pow,one_mul] at hz
    rw [hhi,← hz,mul_zero]
  have hd : (moments M q).natDegree ≤ a+b-3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he : n = a+b-2
    · rwa [he]
    · exact natDegree_le_iff_coeff_eq_zero.mp (hdeg q) _ (by omega)
  refine ⟨hzero,eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert 0 U) ?_ ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rwa [← coeff_zero_eq_eval_zero]
    · exact hq _ hz
  · rw [Finset.card_insert_of_notMem hUz]; omega

#print axioms moments_antidiagonals

abbrev MomentLabel (a b : ℕ) := Fin (a+b-1) ⊕ Fin (a+b-3)

def momentX (q : K) (r : MomentLabel a b) (i : Fin a) : K :=
  match r with
  | .inl t => (t.val : K)^i.val
  | .inr t => (q * (t.val+1 : ℕ))^i.val

def momentY (r : MomentLabel a b) (j : Fin b) : K :=
  match r with
  | .inl t => (t.val : K)^j.val
  | .inr t => ((t.val+1 : ℕ) : K)^j.val

theorem concrete_moments [CharZero K] (M : Fin a → Fin b → K)
    (q : K) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b)
    (h : ∀ r : MomentLabel a b, ∑ p : Fin a × Fin b,
      momentX q r p.1 * momentY r p.2 * M p.1 p.2 = 0) :
    moments M 1 = 0 ∧ moments M q = 0 := by
  classical
  let f : Fin (a+b-1) ↪ K := ⟨fun i => (i.val : K), fun _ _ z =>
    Fin.ext (Nat.cast_injective z)⟩
  let g : Fin (a+b-3) ↪ K := ⟨fun i => ((i.val+1 : ℕ) : K), fun _ _ z =>
    Fin.ext (Nat.succ.inj (Nat.cast_injective z))⟩
  refine moments_antidiagonals M q ha hb hsize
    (Finset.univ.map f) (Finset.univ.map g) (by simp) (by simp) ?_ ?_ ?_
  · intro hz
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hz
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)) hi
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    rw [moments_eval]
    change (∑ p : Fin a × Fin b, (1 * (i.val : K)) ^ p.1.val * (i.val : K) ^ p.2.val * M p.1 p.2) = 0
    simpa [momentX,momentY] using h (.inl i)
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    rw [moments_eval]
    simpa [g,momentX,momentY] using h (.inr i)

#print axioms concrete_moments
end RectangularH3.Contact
