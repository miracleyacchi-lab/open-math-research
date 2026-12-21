import X2HornerCoefficientShift0203
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Monic

namespace RectangularH3.X2
open Polynomial

noncomputable def hornerPoly0203 {k : Type*} [Field k] (d : ℕ → k) : ℕ → k[X]
  | 0 => 1
  | n+1 => X * hornerPoly0203 d n + C (d (n+1))

theorem horner_poly_eval_0203 {k : Type*} [Field k] (d : ℕ → k) (s : k) (n : ℕ) :
    (hornerPoly0203 d n).eval s = hornerPrefix0203 d s n := by
  induction n with
  | zero => simp [hornerPoly0203,hornerPrefix0203]
  | succ n ih => rw [hornerPoly0203,hornerPrefix0203,eval_add,eval_mul,eval_X,eval_C,ih]

theorem horner_poly_eq_of_same_0203 {k : Type*} [Field k] (d e : ℕ → k) (n : ℕ)
    (he : ∀ i, i ≤ n → d i = e i) :
    hornerPoly0203 d n = hornerPoly0203 e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hornerPoly0203,hornerPoly0203,he _ le_rfl,ih (fun i hi => he i (by omega))]

theorem horner_poly_monic_degree_0203 {k : Type*} [Field k] (d : ℕ → k) (n : ℕ) :
    (hornerPoly0203 d n).Monic ∧ (hornerPoly0203 d n).natDegree = n := by
  induction n with
  | zero => simp [hornerPoly0203]
  | succ n ih =>
    have hm := Polynomial.monic_X.mul ih.1
    have hd : (X * hornerPoly0203 d n).natDegree = n+1 := by
      rw [Polynomial.natDegree_X_mul ih.1.ne_zero,ih.2]
    rw [hornerPoly0203]
    refine ⟨hm.add_of_left ?_, Polynomial.natDegree_add_C.trans hd⟩
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact degree_C_le.trans_lt (by exact_mod_cast (Nat.zero_lt_succ n))

theorem monic_eq_horner_poly_0203 {k : Type*} [Field k] (n : ℕ) (P : k[X])
    (hP : P.Monic) (hd : P.natDegree = n) :
    ∃ d, hornerPoly0203 d n = P := by
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    rw [hornerPoly0203,eq_C_of_natDegree_eq_zero hd]
    have hc := hP.coeff_natDegree
    rw [hd] at hc
    rw [hc, map_one]
  | succ n ih =>
    have hdeg : P.divX.natDegree = n := by
      rw [natDegree_divX_eq_natDegree_tsub_one,hd]
      omega
    have hmo : P.divX.Monic := by
      change P.divX.coeff P.divX.natDegree = 1
      rw [hdeg,coeff_divX,← hd]
      exact hP.coeff_natDegree
    obtain ⟨d,hD⟩ := ih P.divX hmo hdeg
    let e := Function.update d (n+1) (P.coeff 0)
    have hSame : hornerPoly0203 e n = hornerPoly0203 d n := by
      apply horner_poly_eq_of_same_0203
      intro i hi
      exact Function.update_of_ne (by omega : i ≠ n+1) _ _
    have he : e (n+1) = P.coeff 0 := Function.update_self _ _ _
    refine ⟨e,?_⟩
    rw [hornerPoly0203,hSame,hD,he,X_mul_divX_add]

theorem basic_horner_original_roots_0203 {k B : Type*} [Field k] [Fintype B]
    (s : B → k) :
    ∃ d, hornerPoly0203 d (Fintype.card B) = ∏ j, (X - C (s j)) ∧
      ∀ j, hornerPrefix0203 d (s j) (Fintype.card B) = 0 := by
  classical
  let H : k[X] := ∏ j, (X - C (s j))
  have hm : H.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hd : H.natDegree = Fintype.card B := by
    dsimp [H]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp
  obtain ⟨d,hD⟩ := monic_eq_horner_poly_0203 _ H hm hd
  refine ⟨d,hD,?_⟩
  intro j
  rw [← horner_poly_eval_0203,hD]
  change (∏ i, (X - C (s i))).eval (s j) = 0
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

#print axioms horner_poly_monic_degree_0203
#print axioms basic_horner_original_roots_0203
end RectangularH3.X2
