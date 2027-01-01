import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

section

-- ResearchVerification.Friedland.GroupedCollisionGlue
section


/-!
Actual shared-factor collision gluing, independent of algebraic-geometric
dimension estimates. This module gives a conditional bridge from literal
local detector injectivity to the original three-arm surjectivity statement.
It does not assert the remaining local detector rank theorems.
-/

namespace ResearchVerification.Friedland.GroupedCollisionGlue

open scoped BigOperators

variable {K I J C R : Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype C]

def eval3 (F : I × J × C → K) (x : I → K) (y : J → K) (z : C → K) : K :=
  ∑ q : I × J × C, F q * x q.1 * y q.2.1 * z q.2.2

theorem eval3_eq_of_first_product_eq
    {F G : I × J × C → K} {x x' : I → K}
    (h : ∀ q, F q * x q.1 = G q * x' q.1)
    (y : J → K) (z : C → K) :
    eval3 F x y z = eval3 G x' y z := by
  unfold eval3
  apply Finset.sum_congr rfl
  intro q _
  rw [h q]

theorem eval3_sub_first (F : I × J × C → K)
    (x x' : I → K) (y : J → K) (z : C → K) :
    eval3 F (fun i => x i - x' i) y z = eval3 F x y z - eval3 F x' y z := by
  unfold eval3
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

def cut (block : I → ℕ) (b : ℕ) (F : I × J × C → K) : I × J × C → K :=
  fun q => if block q.1 = b then F q else 0

def Conormal (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (F : I × J × C → K) : Prop :=
  (∀ t (u : I → K), eval3 F u (Y t) (Z t) = 0) ∧
  (∀ t (v : J → K), eval3 F (X t) v (Z t) = 0) ∧
  (∀ t (w : C → K), eval3 F (X t) (Y t) w = 0)

/-- The local test is made of literal original radial arms, own long arms,
and actual differences at neighboring marks with equal receiver factors.
No assertion of arbitrary independent quotient entries is included. -/
def LocalDetector (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K) (b : ℕ) : Prop :=
  ∀ F : I × J × C → K,
    (∀ q, block q.1 ≠ b → F q = 0) →
    (∀ t (u : I → K), eval3 F u (Y t) (Z t) = 0) →
    (∀ t, owner t = b →
      (∀ v : J → K, eval3 F (X t) v (Z t) = 0) ∧
      (∀ w : C → K, eval3 F (X t) (Y t) w = 0)) →
    (∀ s t, owner s = b + 1 → owner t = b + 1 →
      (∀ i, block i = b + 1 → X s i = X t i) →
      eval3 F (fun i => X s i - X t i) (Y t) (Z s) = 0) →
    F = 0

/-- Inductively eliminate the actual conormal, in the fixed order of first
blocks. A label is supported on its owner and possibly its previous block.
The local tests are hypotheses of this theorem, not unproved axioms. -/
theorem conormal_zero_of_detectors
    (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hsupport : ∀ t i, block i ≠ owner t → block i + 1 ≠ owner t → X t i = 0)
    (hdet : ∀ b, LocalDetector block owner X Y Z b)
    (F : I × J × C → K) (hF : Conormal X Y Z F) :
    F = 0 := by
  rcases hF with ⟨hr, hy, hz⟩
  have hprefix : ∀ b : ℕ, ∀ q : I × J × C, block q.1 < b → F q = 0 := by
    intro b
    induction b with
    | zero =>
      intro q hq
      omega
    | succ b ih =>
      have ownProduct (t : R) (ht : owner t = b) (q : I × J × C) :
          cut block b F q * X t q.1 = F q * X t q.1 := by
        by_cases hb : block q.1 = b
        · simp [cut, hb]
        · by_cases hp : block q.1 + 1 = owner t
          · have hlt : block q.1 < b := by omega
            simp [cut, hb, ih q hlt]
          · have hx : X t q.1 = 0 :=
                hsupport t q.1 (by omega) hp
            simp [cut, hb, hx]
      have hrad (t : R) (u : I → K) :
          eval3 (cut block b F) u (Y t) (Z t) = 0 := by
        calc
          eval3 (cut block b F) u (Y t) (Z t) =
              eval3 F (fun i => if block i = b then u i else 0) (Y t) (Z t) := by
            apply eval3_eq_of_first_product_eq
            intro q
            by_cases hb : block q.1 = b <;> simp [cut, hb]
          _ = 0 := hr t _
      have hown (t : R) (ht : owner t = b) :
          (∀ v : J → K, eval3 (cut block b F) (X t) v (Z t) = 0) ∧
          (∀ w : C → K, eval3 (cut block b F) (X t) (Y t) w = 0) := by
        constructor
        · intro v
          exact (eval3_eq_of_first_product_eq (ownProduct t ht) v (Z t)).trans (hy t v)
        · intro w
          exact (eval3_eq_of_first_product_eq (ownProduct t ht) (Y t) w).trans (hz t w)
      have hcross (s t : R) (hs : owner s = b + 1) (ht : owner t = b + 1)
          (he : ∀ i, block i = b + 1 → X s i = X t i) :
          eval3 (cut block b F) (fun i => X s i - X t i) (Y t) (Z s) = 0 := by
        have hprod (q : I × J × C) :
            cut block b F q * (X s q.1 - X t q.1) =
              F q * (X s q.1 - X t q.1) := by
          by_cases hb : block q.1 = b
          · simp [cut, hb]
          · by_cases hb' : block q.1 = b + 1
            · simp [cut, hb, he q.1 hb']
            · have hx : X s q.1 = 0 :=
                  hsupport s q.1 (by omega) (by omega)
              have hx' : X t q.1 = 0 :=
                  hsupport t q.1 (by omega) (by omega)
              simp [cut, hb, hx, hx']
        calc
          eval3 (cut block b F) (fun i => X s i - X t i) (Y t) (Z s) =
              eval3 F (fun i => X s i - X t i) (Y t) (Z s) :=
            eval3_eq_of_first_product_eq hprod (Y t) (Z s)
          _ = eval3 F (X s) (Y t) (Z s) - eval3 F (X t) (Y t) (Z s) :=
            eval3_sub_first F (X s) (X t) (Y t) (Z s)
          _ = 0 := by rw [hy s (Y t), hz t (Z s), sub_self]
      have hbzero : cut block b F = 0 :=
        hdet b (cut block b F) (by intro q hq; simp [cut, hq]) hrad hown hcross
      intro q hq
      by_cases hl : block q.1 < b
      · exact ih q hl
      · have he : block q.1 = b := by omega
        simpa [cut, he] using congrFun hbzero q
  funext q
  exact hprefix (block q.1 + 1) q (by omega)

/-- Basis-coordinate equations imply the corresponding entire long arm.
This elementary sum identity is valid for any finite indexing types. -/
theorem weighted_eval_zero {Q V : Type*} [Fintype Q] [Fintype V] [DecidableEq V]
    (w : Q → K) (idx : Q → V)
    (h : ∀ j : V, (∑ q : Q, if idx q = j then w q else 0) = 0)
    (x : V → K) : (∑ q : Q, w q * x (idx q)) = 0 := by
  classical
  calc
    (∑ q : Q, w q * x (idx q)) =
        ∑ q : Q, ∑ j : V, (if idx q = j then w q else 0) * x j := by
      apply Finset.sum_congr rfl
      intro q _
      simp [ite_mul]
    _ = ∑ j : V, ∑ q : Q, (if idx q = j then w q else 0) * x j :=
      Finset.sum_comm
    _ = ∑ j : V, (∑ q : Q, if idx q = j then w q else 0) * x j := by
      simp only [Finset.sum_mul]
    _ = 0 := by simp [h]

variable [Fintype R] [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- The original Jacobian matrix, with a column for each of the three arms
of every actual point. -/
def tangent (X : R → I → K) (Y : R → J → K) (Z : R → C → K) :
    Matrix (I × J × C) (R × (I ⊕ (J ⊕ C))) K :=
  fun q (t, d) =>
    match d with
    | .inl i => if i = q.1 then Y t q.2.1 * Z t q.2.2 else 0
    | .inr (.inl j) => if j = q.2.1 then X t q.1 * Z t q.2.2 else 0
    | .inr (.inr k) => if k = q.2.2 then X t q.1 * Y t q.2.1 else 0

theorem matrix_action (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (w : R × (I ⊕ (J ⊕ C)) → K) (i : I) (j : J) (k : C) :
    (tangent X Y Z).mulVec w (i,j,k) =
      ∑ t : R, (w (t,.inl i) * (Y t j * Z t k) +
        X t i * (w (t,.inr (.inl j)) * Z t k) +
        X t i * (Y t j * w (t,.inr (.inr k)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [tangent, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Every actual annihilator is zero iff the original tangent map has full
row rank. This direction uses only finite-dimensional linear algebra. -/
theorem spans_of_conormal_zero (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hzero : ∀ F : I × J × C → K, Conormal X Y Z F → F = 0) :
    ∀ T : I → J → C → K, ∃ u : R → I → K, ∃ v : R → J → K,
      ∃ w : R → C → K, ∀ i j k,
        T i j k = ∑ t : R, (u t i * (Y t j * Z t k) +
          X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  classical
  let M := tangent X Y Z
  have hind : LinearIndependent K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hcol (s : R × (I ⊕ (J ⊕ C))) :
        (∑ p : I × J × C, f p * M p s) = 0 := by
      simpa [Matrix.row] using congrFun hf s
    have hr (t : R) (u : I → K) : eval3 f u (Y t) (Z t) = 0 := by
      let w : I × J × C → K := fun p => f p * Y t p.2.1 * Z t p.2.2
      have hh (i : I) : (∑ p : I × J × C, if p.1 = i then w p else 0) = 0 := by
        simpa [M, tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inl i)
      calc
        eval3 f u (Y t) (Z t) = ∑ p : I × J × C, w p * u p.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [w]
          ring
        _ = 0 := weighted_eval_zero w Prod.fst hh u
    have hy (t : R) (v : J → K) : eval3 f (X t) v (Z t) = 0 := by
      let w : I × J × C → K := fun p => f p * X t p.1 * Z t p.2.2
      have hh (j : J) : (∑ p : I × J × C, if p.2.1 = j then w p else 0) = 0 := by
        simpa [M, tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inl j))
      calc
        eval3 f (X t) v (Z t) = ∑ p : I × J × C, w p * v p.2.1 := by
          unfold eval3
          apply Finset.sum_congr rfl
          intro p _
          dsimp [w]
          ring
        _ = 0 := weighted_eval_zero w (fun p => p.2.1) hh v
    have hz (t : R) (w : C → K) : eval3 f (X t) (Y t) w = 0 := by
      let v : I × J × C → K := fun p => f p * X t p.1 * Y t p.2.1
      have hh (k : C) : (∑ p : I × J × C, if p.2.2 = k then v p else 0) = 0 := by
        simpa [M, tangent, v, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inr k))
      exact weighted_eval_zero v (fun p => p.2.2) hh w
    exact congrFun (hzero f ⟨hr,hy,hz⟩) q
  have hdim : Module.finrank K (LinearMap.range M.mulVecLin) =
      Module.finrank K (I × J × C → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hsurj : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  intro T
  obtain ⟨w, hw⟩ := hsurj (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i), fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)

/-- Full original tangent witness from simultaneous actual local detectors.
The same point factors occur throughout. -/
theorem spans_of_detectors (block : I → ℕ) (owner : R → ℕ)
    (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (hsupport : ∀ t i, block i ≠ owner t → block i + 1 ≠ owner t → X t i = 0)
    (hdet : ∀ b, LocalDetector block owner X Y Z b) :
    ∀ T : I → J → C → K, ∃ u : R → I → K, ∃ v : R → J → K,
      ∃ w : R → C → K, ∀ i j k,
        T i j k = ∑ t : R, (u t i * (Y t j * Z t k) +
          X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  apply spans_of_conormal_zero
  exact conormal_zero_of_detectors block owner X Y Z hsupport hdet

/-- Characteristic-zero lift of a finite modular right inverse. Generalizes
the GF(3) certificate lemma in the merged six-slice ancestor. The user
supplies an actual integer matrix and an actual modular right inverse. -/
theorem modular_right_inverse_lift {Q D : Type*} [Fintype Q] [DecidableEq Q] [Fintype D]
    (p : ℕ) [Fact p.Prime]
    (A : Matrix Q D ℤ) (B : Matrix D Q ℤ)
    (h : A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C₀ := A * B
  have hp : ((C₀.det : ℤ) : ZMod p) = 1 := by
    change (Int.castRingHom (ZMod p)) C₀.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C₀ = A * B from rfl,
      Matrix.map_mul, h, Matrix.det_one]
  have hn : C₀.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hp
    exact zero_ne_one hp
  have hu : IsUnit (C₀.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C₀.det : ℂ) ≠ 0
    exact_mod_cast hn
  have hs : Function.Surjective (C₀.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hs y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

end ResearchVerification.Friedland.GroupedCollisionGlue

end

-- ResearchVerification.Friedland.CommonBorderGlue
section


/-! Common specialization and exact border gluing. The two local
specializations may differ; a product of actual determinant polynomials
makes them compatible. No generic-independent-subspace assumption. -/

namespace ResearchVerification.Friedland.CommonBorderGlue

open MvPolynomial
open scoped BigOperators

variable {I J U V P : Type} [Fintype I] [Fintype J]
  [Fintype U] [Fintype V]

/-- A right inverse at one specialization gives a nonzero polynomial
whose nonvanishing suffices for surjectivity. Adapted from the upstream
ThreeEvenWitness.surjectivity_polynomial in merged reduction
Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3. -/
theorem surjectivity_polynomial [DecidableEq I]
    (M : Matrix I U (MvPolynomial P ℂ)) (x₀ : P → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧ ∀ x : P → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial P ℂ)
  have specialize (x : P → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial P ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

/-- Two actual polynomial matrices on the SAME parameter space have
simultaneously surjective specializations when each has one separately. -/
theorem common_specialization [DecidableEq I] [DecidableEq J]
    (A : Matrix I U (MvPolynomial P ℂ)) (B : Matrix J V (MvPolynomial P ℂ))
    (ha : ∃ x : P → ℂ, Function.Surjective (A.map (eval x)).mulVec)
    (hb : ∃ x : P → ℂ, Function.Surjective (B.map (eval x)).mulVec) :
    ∃ x : P → ℂ, Function.Surjective (A.map (eval x)).mulVec ∧
      Function.Surjective (B.map (eval x)).mulVec := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨Q, hQ, hqa⟩ := surjectivity_polynomial A x hx
  obtain ⟨S, hS, hsb⟩ := surjectivity_polynomial B y hy
  have h : ∃ z : P → ℂ, eval z Q ≠ 0 ∧ eval z S ≠ 0 := by
    by_contra! hn
    apply (mul_ne_zero hQ hS)
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases hz : eval z Q = 0
    · exact mul_eq_zero.mpr (Or.inl hz)
    · exact mul_eq_zero.mpr (Or.inr (hn z hz))
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, hqa z hz, hsb z hz'⟩

section Linear

variable {K : Type*} [Field K]

omit [Fintype I] [Fintype J] in
/-- Correct the border first and the interior afterwards. The interior
columns must have zero restriction to the border, but the other columns
need not vanish on the interior. -/
theorem surjective_of_base_and_border
    (M : Matrix (I ⊕ J) (U ⊕ V) K)
    (hzero : ∀ j u, M (.inr j) (.inl u) = 0)
    (hbase : Function.Surjective (M.submatrix Sum.inl Sum.inl).mulVec)
    (hborder : Function.Surjective (M.submatrix Sum.inr id).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v, hv⟩ := hborder (fun j => T (.inr j))
  obtain ⟨u, hu⟩ := hbase (fun i => T (.inl i) - M.mulVec v (.inl i))
  let w : U ⊕ V → K := Sum.elim u (fun _ => 0)
  have hi (i : I) : M.mulVec w (.inl i) = T (.inl i) - M.mulVec v (.inl i) := by
    have h := congrFun hu i
    simpa [Matrix.mulVec, dotProduct, w, Fintype.sum_sum_type, Matrix.submatrix_apply] using h
  have hj (j : J) : M.mulVec w (.inr j) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w, hzero]
  refine ⟨v + w, ?_⟩
  funext q
  have hadd : M.mulVec (v+w) q = M.mulVec v q + M.mulVec w q := by
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hadd]
  rcases q with i | j
  · rw [hi]
    ring
  · have h := congrFun hv j
    have h' : M.mulVec v (.inr j) = T (.inr j) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using h
    rw [hj, h', add_zero]

end Linear

/-- Exact polynomial border gluing, including the simultaneous actual
specialization. This lemma is independent of all geometric rank estimates. -/
theorem polynomial_border_glue [DecidableEq I] [DecidableEq J]
    (M : Matrix (I ⊕ J) (U ⊕ V) (MvPolynomial P ℂ))
    (hzero : ∀ j u, M (.inr j) (.inl u) = 0)
    (hbase : ∃ x : P → ℂ,
      Function.Surjective ((M.submatrix Sum.inl Sum.inl).map (eval x)).mulVec)
    (hborder : ∃ x : P → ℂ,
      Function.Surjective ((M.submatrix Sum.inr id).map (eval x)).mulVec) :
    ∃ x : P → ℂ, Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨x, hx, hy⟩ := common_specialization
    (M.submatrix Sum.inl Sum.inl) (M.submatrix Sum.inr id) hbase hborder
  refine ⟨x, surjective_of_base_and_border (M.map (eval x)) ?_ ?_ ?_⟩
  · intro j u
    simp [Matrix.map_apply, hzero]
  · exact hx
  · exact hy


end ResearchVerification.Friedland.CommonBorderGlue

end

-- ResearchVerification.Friedland.TensorBorderGlue
section


/-! Width growth using the literal tangent matrix, with padded old
points and additional unrestricted points. The base and border witnesses
need not have equal factors before specialization. -/

namespace ResearchVerification.Friedland.TensorBorderGlue

open MvPolynomial
open scoped BigOperators

section Matrix

variable {Q D A B U : Type} [Fintype D] [Fintype U]
  {K : Type*} [Field K] [DecidableEq D]

/-- Extend a vector supported on a family of columns by adding the
coordinates over the fibers. This works even without injectivity. -/
theorem mulVec_column_extension (M : Matrix Q D K) (c : U → D) (v : U → K) (q : Q) :
    M.mulVec (fun d => ∑ u : U, if c u=d then v u else 0) q =
      ∑ u : U, M q (c u)*v u := by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_ite]

/-- Row coverage and vanishing of the interior columns on the border
are enough to combine the two surjections. -/
theorem glue_covered (M : Matrix Q D K) (rowA : A → Q) (rowB : B → Q)
    (colA : U → D)
    (hcover : ∀ q, (∃ i, rowA i=q) ∨ (∃ j, rowB j=q))
    (hzero : ∀ j u, M (rowB j) (colA u)=0)
    (ha : Function.Surjective (M.submatrix rowA colA).mulVec)
    (hb : Function.Surjective (M.submatrix rowB id).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hb (fun j => T (rowB j))
  obtain ⟨u,hu⟩ := ha (fun i => T (rowA i)-M.mulVec v (rowA i))
  let w : D → K := fun d => ∑ j : U, if colA j=d then u j else 0
  refine ⟨v+w,?_⟩
  funext q
  have hadd : M.mulVec (v+w) q = M.mulVec v q+M.mulVec w q := by
    simp [Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  rw [hadd]
  rcases hcover q with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · have H := congrFun hu i
    have H' : M.mulVec w (rowA i) = T (rowA i)-M.mulVec v (rowA i) := by
      change M.mulVec (fun d => ∑ j : U, if colA j=d then u j else 0) (rowA i)=_
      rw [mulVec_column_extension]
      exact H
    rw [H']
    ring
  · have H : M.mulVec v (rowB j) = T (rowB j) := congrFun hv j
    have hw : M.mulVec w (rowB j) = ∑ k : U, M (rowB j) (colA k)*u k :=
      mulVec_column_extension M colA u (rowB j)
    rw [H,hw]
    simp [hzero]

end Matrix

variable {A B H R S : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

abbrev Axis (B H : Type) := B ⊕ H
abbrev Pt (R S : Type) := R ⊕ S
abbrev OldCol (A B R : Type) := R × (A ⊕ (B ⊕ B))
abbrev FullCol (A B H R S : Type) :=
  Pt R S × (A ⊕ (Axis B H ⊕ Axis B H))
abbrev BaseRow (A B : Type) := A × B × B
abbrev BorderRow (A B H : Type) := A × ((H × Axis B H) ⊕ (B × H))
abbrev FullRow (A B H : Type) := A × Axis B H × Axis B H
abbrev Param (A B H R S : Type) :=
  OldCol A B R ⊕ (S × (A ⊕ (Axis B H ⊕ Axis B H)))

def oldRow (q : BaseRow A B) : FullRow A B H :=
  (q.1,.inl q.2.1,.inl q.2.2)

def newRow (q : BorderRow A B H) : FullRow A B H :=
  match q.2 with
  | .inl (h,k) => (q.1,.inr h,k)
  | .inr (j,h) => (q.1,.inl j,.inr h)

def oldCol (q : OldCol A B R) : FullCol A B H R S :=
  (.inl q.1,match q.2 with
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl (.inl j))
  | .inr (.inr k) => .inr (.inr (.inl k)))

noncomputable def xp (t : Pt R S) (i : A) : MvPolynomial (Param A B H R S) ℂ :=
  match t with
  | .inl r => X (.inl (r,.inl i))
  | .inr s => X (.inr (s,.inl i))

noncomputable def yp (t : Pt R S) (j : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,j with
  | .inl r,.inl b => X (.inl (r,.inr (.inl b)))
  | .inl _,.inr _ => 0
  | .inr s,j => X (.inr (s,.inr (.inl j)))

noncomputable def zp (t : Pt R S) (k : Axis B H) : MvPolynomial (Param A B H R S) ℂ :=
  match t,k with
  | .inl r,.inl b => X (.inl (r,.inr (.inr b)))
  | .inl _,.inr _ => 0
  | .inr s,k => X (.inr (s,.inr (.inr k)))

/-- No free entries: each matrix coefficient is the product of two actual
factor entries, with the old long factors supported in the old block. -/
noncomputable def fullMatrix : Matrix (FullRow A B H) (FullCol A B H R S)
    (MvPolynomial (Param A B H R S) ℂ) :=
  fun q (t,d) => match d with
    | .inl i => if i=q.1 then yp t q.2.1*zp t q.2.2 else 0
    | .inr (.inl j) => if j=q.2.1 then xp t q.1*zp t q.2.2 else 0
    | .inr (.inr k) => if k=q.2.2 then xp t q.1*yp t q.2.1 else 0

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H] in
/-- All the original tensor coordinates are covered by the disjoint old
block and its actual border. -/
theorem row_cover (q : FullRow A B H) :
    (∃ i : BaseRow A B, oldRow i=q) ∨ (∃ j : BorderRow A B H, newRow j=q) := by
  obtain ⟨i,j,k⟩ := q
  rcases j with j | j
  · rcases k with k | k
    · exact Or.inl ⟨(i,j,k),rfl⟩
    · exact Or.inr ⟨(i,.inr (j,k)),rfl⟩
  · exact Or.inr ⟨(i,.inl (j,k)),rfl⟩

omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
theorem old_column_zero (q : BorderRow A B H) (c : OldCol A B R) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) (newRow q) (oldCol c)=0 := by
  rcases q with ⟨i,⟨j,k⟩|⟨j,k⟩⟩ <;>
    rcases c with ⟨t,a|b|c⟩ <;>
    simp [fullMatrix,newRow,oldCol,xp,yp,zp]

def BaseWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      oldRow oldCol).map (eval x)).mulVec

def BorderWitness : Prop :=
  ∃ x : Param A B H R S → ℂ,
    Function.Surjective (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      newRow id).map (eval x)).mulVec

/-- Common specialization and the explicit zero block give the full
actual tangent spanning map from independently witnessed old and border
rank conditions. -/
theorem grow (hb : BaseWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S))
    (hr : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    ∃ x : Param A B H R S → ℂ,
      Function.Surjective ((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x)).mulVec := by
  classical
  let M := fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)
  obtain ⟨x,hx,hy⟩ := CommonBorderGlue.common_specialization
    (M.submatrix oldRow oldCol) (M.submatrix newRow id) hb hr
  refine ⟨x,glue_covered (M.map (eval x)) oldRow newRow oldCol row_cover ?_ hx hy⟩
  intro j u
  simp [M,Matrix.map_apply,old_column_zero]

omit [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] in
/-- Entrywise evaluation equals the original tangent matrix used by the
existing conormal and finite-field verification modules. -/
theorem evaluate_full (x : Param A B H R S → ℂ) :
    (fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x) =
      GroupedCollisionGlue.tangent
        (fun t i => eval x (xp t i)) (fun t j => eval x (yp t j))
        (fun t k => eval x (zp t k)) := by
  ext ⟨i,j,k⟩ ⟨t,d⟩
  rcases d with i'|j'|k'
  · by_cases h : i'=i <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : j'=j <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]
  · by_cases h : k'=k <;> simp [fullMatrix,GroupedCollisionGlue.tangent,Matrix.map_apply,h]


end ResearchVerification.Friedland.TensorBorderGlue

end

-- ResearchVerification.Friedland.SquareH2.CompactElimination1009
section


/-! Modulus-1009 specialization of the existing compact exact elimination checker. Only the selected columns and one pivot-row
index per step are needed; no dense inverse matrices are stored.
The checker uses bounded integer arithmetic and its soundness is
proved by preservation of the original kernel. -/

namespace ResearchVerification.Friedland.CompactElimination1009

open Matrix
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime1009 : Nat.Prime 1009 := by
  decide +kernel

abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

def entry {n : ℕ} (A : Table n) (i j : Fin n) : ℤ :=
  A[i.val][j.val]

def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

def asMod {n : ℕ} (A : Table n) : Matrix (Fin n) (Fin n) (ZMod 1009) :=
  fun i j => entry A i j

theorem asMod_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    asMod (ofMatrix A) = A.map (Int.castRingHom (ZMod 1009)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]

/-- A row swap need not be recorded as a dense permutation matrix. -/
def swapRows {n : ℕ} (A : Table n) (k p : Fin n) : Table n :=
  Vector.ofFn (fun i => A[(Equiv.swap k p i).val])

theorem swap_entry {n : ℕ} (A : Table n) (k p i j : Fin n) :
    entry (swapRows A k p) i j=entry A (Equiv.swap k p i) j := by
  simp [swapRows,entry]

/-- Clear the pivot column below the diagonal using only integer
multiplication, subtraction and remainder. Rows whose entry already
vanishes are not modified. -/
def clearBelow {n : ℕ} (A : Table n) (k : Fin n) : Table n :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i k % 1009 ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k k*entry A i j-entry A i k*entry A k j)%1009
    else A[i.val]

theorem clear_entry {n : ℕ} (A : Table n) (k i j : Fin n) :
    entry (clearBelow A k) i j =
      if k < i ∧ entry A i k % 1009 ≠ 0 then
        (entry A k k*entry A i j-entry A i k*entry A k j)%1009
      else entry A i j := by
  have hrow : (clearBelow A k)[i.val] =
      (if k < i ∧ entry A i k % 1009 ≠ 0 then
        Vector.ofFn (fun j : Fin n =>
          (entry A k k*entry A i j-entry A i k*entry A k j)%1009)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i k % 1009 ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ n => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ n => row[j.val]) hrow

def step {n : ℕ} (A : Table n) (kp : Fin n × Fin n) : Table n :=
  clearBelow (swapRows A kp.1 kp.2) kp.1

def replay {n : ℕ} (A : Table n) : List (Fin n × Fin n) → Table n
  | [] => A
  | kp::rest => replay (step A kp) rest

/-- Every elimination row is a linear combination of the original
rows. This holds even for malformed traces or zero pivots. -/
theorem swap_kernel {n : ℕ} (A : Table n) (k p : Fin n)
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (swapRows A k p)).mulVec v=0 := by
  funext i
  have H := congrFun hv (Equiv.swap k p i)
  simpa only [Matrix.mulVec,dotProduct,asMod,swap_entry,Pi.zero_apply] using H

theorem clear_kernel {n : ℕ} (A : Table n) (k : Fin n)
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (clearBelow A k)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i k % 1009 ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod 1009)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod 1009)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow A k) i j : ZMod 1009)*v j)=0
    have hcast (z : ℤ) : ((z % 1009 : ℤ) : ZMod 1009) = (z : ZMod 1009) :=
      ZMod.intCast_mod z 1009
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k k : ZMod 1009)*(∑ j,(entry A i j : ZMod 1009)*v j) -
          (entry A i k : ZMod 1009)*(∑ j,(entry A k j : ZMod 1009)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi

theorem replay_kernel {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (replay A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih (step A kp) (clear_kernel _ _ v (swap_kernel A kp.1 kp.2 v hv))

/-- The checker accepts exactly a triangular output with nonzero
diagonal. It does not trust the trace producer. -/
def upperOK {n : ℕ} (A : Table n) : Bool :=
  (List.finRange n).all fun i =>
    decide ((entry A i i : ZMod 1009) ≠ 0) &&
      (List.finRange n).all fun j =>
        if j < i then decide ((entry A i j : ZMod 1009)=0) else true

def check {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n)) : Bool :=
  upperOK (replay A trace)

theorem upper_sound {n : ℕ} (A : Table n) (h : upperOK A=true) :
    (asMod A).IsUpperTriangular ∧ ∀ i,(asMod A) i i ≠ 0 := by
  have hh (i : Fin n) :=
    List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro i j hij
    change j < i at hij
    have H := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hh i)).2 j
      (List.mem_finRange j)
    simpa [asMod,hij] using H
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hh i)).1

theorem check_unit {n : ℕ} (A : Table n) (trace : List (Fin n × Fin n))
    (h : check A trace=true) : IsUnit (asMod A) := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  obtain ⟨htri,hdiag⟩ := upper_sound (replay A trace) h
  have hu : IsUnit (asMod (replay A trace)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hk (v : Fin n → ZMod 1009) (hv : (asMod A).mulVec v=0) : v=0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [replay_kernel A trace v hv,Matrix.mulVec_zero]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (asMod A).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  ext v
  simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
  exact ⟨hk v,fun h => by rw [h,Matrix.mulVec_zero]⟩

/-- A verified trace on the literal integer minor proves the original
complex minor invertible, without an external computation axiom. -/
theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (trace : List (Fin n × Fin n)) (h : check (ofMatrix A) trace=true) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨prime1009⟩
  have hu := check_unit (ofMatrix A) trace h
  rw [asMod_ofMatrix] at hu
  have hdet : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

/-- Apply a compact trace to an actual selected-column minor.
The selection is part of the finite certificate and must use
the original column matrix. -/
theorem selected_surjective {n : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix (Fin n) U ℤ) (c : Fin n → U)
    (trace : List (Fin n × Fin n))
    (h : check (ofMatrix (A.submatrix id c)) trace=true) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    (complex_unit (A.submatrix id c) trace h)
  intro T
  obtain ⟨v,hv⟩ := hs T
  refine ⟨fun u => ∑ j : Fin n,if c j=u then v j else 0,?_⟩
  funext i
  rw [TensorBorderGlue.mulVec_column_extension]
  exact congrFun hv i


end ResearchVerification.Friedland.CompactElimination1009

end

-- ResearchVerification.Friedland.SquareH2.RectangularReplay1009
section


/-! Rectangular fraction-free row replay. Only a genuine original
row combination is ever used, even for a malformed pivot trace. -/
namespace ResearchVerification.Friedland.SquareH2.RectangularReplay1009

open Matrix
open scoped BigOperators

abbrev Table (r c : ℕ) := Vector (Vector ℤ c) r

def entry {r c : ℕ} (A : Table r c) (i : Fin r) (j : Fin c) : ℤ :=
  A[i.val][j.val]

def ofMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : Table r c :=
  Vector.ofFn (fun i => Vector.ofFn (A i))

def asMod {r c : ℕ} (A : Table r c) : Matrix (Fin r) (Fin c) (ZMod 1009) :=
  fun i j => entry A i j

theorem asMod_ofMatrix {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) :
    asMod (ofMatrix A)=A.map (Int.castRingHom (ZMod 1009)) := by
  ext i j
  simp [asMod,ofMatrix,entry,Matrix.map_apply]

def clearBelow {r c : ℕ} (A : Table r c) (k : Fin r) (p : Fin c) : Table r c :=
  Vector.ofFn fun i =>
    if k < i ∧ entry A i p % 1009 ≠ 0 then
      Vector.ofFn fun j =>
        (entry A k p*entry A i j-entry A i p*entry A k j)%1009
    else A[i.val]

theorem clear_entry {r c : ℕ} (A : Table r c) (k i : Fin r) (p j : Fin c) :
    entry (clearBelow A k p) i j =
      if k < i ∧ entry A i p % 1009 ≠ 0 then
        (entry A k p*entry A i j-entry A i p*entry A k j)%1009
      else entry A i j := by
  have hrow : (clearBelow A k p)[i.val]=
      (if k < i ∧ entry A i p % 1009 ≠ 0 then
        Vector.ofFn (fun j : Fin c =>
          (entry A k p*entry A i j-entry A i p*entry A k j)%1009)
      else A[i.val]) := by
    unfold clearBelow
    rw [Vector.getElem_ofFn]
  by_cases h : k < i ∧ entry A i p % 1009 ≠ 0
  · rw [if_pos h] at hrow
    rw [if_pos h]
    have H := congrArg (fun row : Vector ℤ c => row[j.val]) hrow
    simpa only [entry,Vector.getElem_ofFn] using H
  · rw [if_neg h] at hrow
    rw [if_neg h]
    exact congrArg (fun row : Vector ℤ c => row[j.val]) hrow

def replay {r c : ℕ} (A : Table r c) : List (Fin r × Fin c) → Table r c
  | [] => A
  | kp::rest => replay (clearBelow A kp.1 kp.2) rest

theorem clear_kernel {r c : ℕ} (A : Table r c) (k : Fin r) (p : Fin c)
    (v : Fin c → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (clearBelow A k p)).mulVec v=0 := by
  funext i
  by_cases h : k < i ∧ entry A i p % 1009 ≠ 0
  · have hi : (∑ j,(entry A i j : ZMod 1009)*v j)=0 := congrFun hv i
    have hk : (∑ j,(entry A k j : ZMod 1009)*v j)=0 := congrFun hv k
    change (∑ j,(entry (clearBelow A k p) i j : ZMod 1009)*v j)=0
    have hcast (z : ℤ) : ((z % 1009 : ℤ) : ZMod 1009)=(z : ZMod 1009) :=
      ZMod.intCast_mod z 1009
    simp only [clear_entry,if_pos h]
    simp_rw [hcast,Int.cast_sub,Int.cast_mul]
    calc
      _ = (entry A k p : ZMod 1009)*(∑ j,(entry A i j : ZMod 1009)*v j) -
          (entry A i p : ZMod 1009)*(∑ j,(entry A k j : ZMod 1009)*v j) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hi,hk,mul_zero,mul_zero,sub_zero]
  · have hi := congrFun hv i
    simpa only [Matrix.mulVec,dotProduct,asMod,clear_entry,if_neg h] using hi

theorem replay_kernel {r c : ℕ} (A : Table r c) (trace : List (Fin r × Fin c))
    (v : Fin c → ZMod 1009) (hv : (asMod A).mulVec v=0) :
    (asMod (replay A trace)).mulVec v=0 := by
  induction trace generalizing A with
  | nil => exact hv
  | cons kp rest ih =>
    exact ih _ (clear_kernel A kp.1 kp.2 v hv)


end ResearchVerification.Friedland.SquareH2.RectangularReplay1009

end

-- ResearchVerification.Friedland.TensorBorderDuality
section


/-! Exact border duality: a linear dependence among projected tangent
rows extends by zero to a conormal of the entire original tangent map.
This closes the logical interface between actual conormal elimination and
the polynomial border witness. -/

namespace ResearchVerification.Friedland.TensorBorderDuality

open TensorBorderGlue GroupedCollisionGlue
open MvPolynomial
open scoped BigOperators

section Conormal

variable {K I J C R : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- Literal column equations imply the full three original long/radial
arms, by finite summation, not a generic rank argument. -/
theorem conormal_of_columns (X : R → I → K) (Y : R → J → K) (Z : R → C → K)
    (f : I × J × C → K)
    (hcol : ∀ s : R × (I ⊕ (J ⊕ C)),
      (∑ p : I × J × C, f p * tangent X Y Z p s)=0) :
    Conormal X Y Z f := by
  classical
  have hr (t : R) (u : I → K) : eval3 f u (Y t) (Z t) = 0 := by
    let w : I × J × C → K := fun p => f p * Y t p.2.1 * Z t p.2.2
    have hh (i : I) : (∑ p : I × J × C, if p.1 = i then w p else 0) = 0 := by
      simpa [tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inl i)
    calc
      eval3 f u (Y t) (Z t) = ∑ p : I × J × C, w p * u p.1 := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro p _
        dsimp [w]
        ring
      _ = 0 := weighted_eval_zero w Prod.fst hh u
  have hy (t : R) (v : J → K) : eval3 f (X t) v (Z t) = 0 := by
    let w : I × J × C → K := fun p => f p * X t p.1 * Z t p.2.2
    have hh (j : J) : (∑ p : I × J × C, if p.2.1 = j then w p else 0) = 0 := by
      simpa [tangent, w, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inl j))
    calc
      eval3 f (X t) v (Z t) = ∑ p : I × J × C, w p * v p.2.1 := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro p _
        dsimp [w]
        ring
      _ = 0 := weighted_eval_zero w (fun p => p.2.1) hh v
  have hz (t : R) (w : C → K) : eval3 f (X t) (Y t) w = 0 := by
    let v : I × J × C → K := fun p => f p * X t p.1 * Y t p.2.1
    have hh (k : C) : (∑ p : I × J × C, if p.2.2 = k then v p else 0) = 0 := by
      simpa [tangent, v, mul_ite, mul_assoc, eq_comm] using hcol (t,.inr (.inr k))
    exact weighted_eval_zero v (fun p => p.2.2) hh w
  exact ⟨hr,hy,hz⟩

end Conormal

variable {A B H R S : Type} [Fintype A] [Fintype B] [Fintype H]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]
  [Fintype R] [Fintype S]

def extendBorder {K : Type*} [Zero K] (f : BorderRow A B H → K) :
    FullRow A B H → K
  | (i,.inr h,k) => f (i,.inl (h,k))
  | (i,.inl j,.inr h) => f (i,.inr (j,h))
  | (_,.inl _,.inl _) => 0

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B] [DecidableEq H] in
theorem extend_on_border {K : Type*} [Zero K]
    (f : BorderRow A B H → K) (q : BorderRow A B H) :
    extendBorder f (newRow q)=f q := by
  rcases q with ⟨i,⟨j,k⟩|⟨j,k⟩⟩ <;> rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq H] in
theorem sum_extension {K : Type*} [Semiring K]
    (f : BorderRow A B H → K) (w : FullRow A B H → K) :
    (∑ q : FullRow A B H, extendBorder f q*w q) =
      ∑ q : BorderRow A B H, f q*w (newRow q) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,extendBorder,newRow,zero_mul,
    Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact add_comm _ _

/-- Zero of every old-old-zero conormal proves surjectivity of the
literal projected matrix on the border coordinates. -/
theorem border_surjective_of_conormal_zero
    (X : Pt R S → A → ℂ) (Y Z : Pt R S → Axis B H → ℂ)
    (hzero : ∀ F : FullRow A B H → ℂ,
      (∀ i j k, F (i,.inl j,.inl k)=0) → Conormal X Y Z F → F=0) :
    Function.Surjective ((tangent X Y Z).submatrix newRow id).mulVec := by
  classical
  let M := (tangent X Y Z).submatrix newRow id
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hcol (s : FullCol A B H R S) :
        (∑ p : BorderRow A B H, f p*M p s)=0 := by
      simpa [Matrix.row] using congrFun hf s
    let F := extendBorder f
    have hfull (s : FullCol A B H R S) :
        (∑ p : FullRow A B H, F p*tangent X Y Z p s)=0 := by
      rw [show F=extendBorder f from rfl,sum_extension]
      exact hcol s
    have hF : F=0 := hzero F (by intro i j k; rfl)
      (conormal_of_columns X Y Z F hfull)
    have H := congrFun hF (newRow q)
    simpa [F,extend_on_border] using H
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin) =
      Module.finrank ℂ (BorderRow A B H → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)

/-- Explicit old-supported factors satisfying border conormal
injectivity supply the exact polynomial BorderWitness. -/
theorem border_witness_of_conormal_zero
    (X : Pt R S → A → ℂ) (Y Z : Pt R S → Axis B H → ℂ)
    (hy : ∀ r h, Y (.inl r) (.inr h)=0)
    (hz : ∀ r h, Z (.inl r) (.inr h)=0)
    (hzero : ∀ F : FullRow A B H → ℂ,
      (∀ i j k, F (i,.inl j,.inl k)=0) → Conormal X Y Z F → F=0) :
    BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S) := by
  let x : Param A B H R S → ℂ := fun p => match p with
    | .inl (r,.inl i) => X (.inl r) i
    | .inl (r,.inr (.inl j)) => Y (.inl r) (.inl j)
    | .inl (r,.inr (.inr k)) => Z (.inl r) (.inl k)
    | .inr (s,.inl i) => X (.inr s) i
    | .inr (s,.inr (.inl j)) => Y (.inr s) j
    | .inr (s,.inr (.inr k)) => Z (.inr s) k
  have hX : (fun t i => eval x (xp t i))=X := by
    funext t i
    cases t <;> simp [xp,x]
  have hY : (fun t j => eval x (yp t j))=Y := by
    funext t j
    cases t <;> cases j <;> simp [yp,x,hy]
  have hZ : (fun t k => eval x (zp t k))=Z := by
    funext t k
    cases t <;> cases k <;> simp [zp,x,hz]
  refine ⟨x,?_⟩
  have hM := evaluate_full x
  rw [hX,hY,hZ] at hM
  change Function.Surjective
    (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).map (eval x)).submatrix newRow id).mulVec
  rw [hM]
  exact border_surjective_of_conormal_zero X Y Z hzero


end ResearchVerification.Friedland.TensorBorderDuality

end

-- ResearchVerification.Friedland.BoundedGrid
section


/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid


end

-- ResearchVerification.Friedland.ThreeSliceAllWidths
section


/-! Explicit three-slice square witness, using actual diagonal width-two
blocks. The proof is by bilinear conormal elimination in every cell. -/
namespace ResearchVerification.Friedland.ThreeSliceAllWidths

open scoped BigOperators
open GroupedCollisionGlue

private def Y (i : Fin 3) (b : Fin 2) : ℂ :=
  if i = 2 ∨ i.val = b.val then 1 else 0

private def shear (t : ℂ) (j i : Fin 3) : ℂ :=
  (if j = i then 1 else 0) + t

private def slice (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (i : Fin 3) (b c : Fin 2) : ℂ :=
  ∑ j, F j b c * shear t j i

private lemma slice_formula (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (i : Fin 3) (b c : Fin 2) :
    slice F t i b c = F i b c + t * (∑ j, F j b c) := by
  simp only [slice, shear, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_mul]
  ring

private lemma slice_sum (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (b c : Fin 2) :
    (∑ i, slice F t i b c) = (1 + 3*t) * (∑ i, F i b c) := by
  simp only [slice_formula, Fin.sum_univ_three]
  ring

private lemma slice_change (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t s : ℂ) (i : Fin 3) (b c : Fin 2) :
    (1 + 3*t) * slice F s i b c =
      (1 + 3*t) * slice F t i b c + (s-t) * (∑ j, slice F t j b c) := by
  rw [slice_sum, slice_formula, slice_formula]
  ring

private lemma slice_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (ht : 1+3*t ≠ 0) (b c : Fin 2)
    (h : ∀ i, slice F t i b c = 0) : ∀ i, F i b c = 0 := by
  have hsum : (∑ i, slice F t i b c) = 0 := by simp [h]
  rw [slice_sum] at hsum
  have hF := (mul_eq_zero.mp hsum).resolve_left ht
  intro i
  simpa [slice_formula, hF] using h i

/-- Homogeneous cross-cell equations. No generic-matrix assumption. -/
private theorem six_zero (A B a b c d e f : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A+B ≠ 0) (hD : 2*A+3*B ≠ 0)
    (h0 : B*(c+e) = 0) (h1 : (A+B)*a-B*e = 0)
    (h2 : (A+B)*d+B*f = 0) (h3 : B*(b-f) = 0)
    (h4 : (A+B)*(e+f)+B*(c+d) = 0)
    (h5 : -(A+B)*(e+f)+B*(a+b) = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have hc : c+e=0 := (mul_eq_zero.mp h0).resolve_left hB
  have hb : b-f=0 := (mul_eq_zero.mp h3).resolve_left hB
  have heq : A*((A+B)*e+(A+2*B)*f)=0 := by
    linear_combination (A+B)*h4 - B*h2 - B*(A+B)*hc
  have hfq : A*((A+2*B)*e+(A+B)*f)=0 := by
    linear_combination -(A+B)*h5 + B*h1 + B*(A+B)*hb
  have heq' := (mul_eq_zero.mp heq).resolve_left hA
  have hfq' := (mul_eq_zero.mp hfq).resolve_left hA
  have heprod : (B*(2*A+3*B))*e=0 := by
    linear_combination (A+2*B)*hfq' - (A+B)*heq'
  have hfprod : (B*(2*A+3*B))*f=0 := by
    linear_combination (A+2*B)*heq' - (A+B)*hfq'
  have he : e=0 := (mul_eq_zero.mp heprod).resolve_left (mul_ne_zero hB hD)
  have hf : f=0 := (mul_eq_zero.mp hfprod).resolve_left (mul_ne_zero hB hD)
  have ha : (A+B)*a=0 := by simpa [he] using h1
  have hd : (A+B)*d=0 := by simpa [hf] using h2
  exact ⟨(mul_eq_zero.mp ha).resolve_left hAB, by simpa [hf] using hb,
    by simpa [he] using hc, (mul_eq_zero.mp hd).resolve_left hAB, he, hf⟩

/-- Two different width-two blocks have complementary actual long arms. -/
private theorem cross_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t s : ℂ) (ht : 1+3*t ≠ 0) (hB : s-t ≠ 0)
    (hAB : (1+3*t)+(s-t) ≠ 0) (hD : 2*(1+3*t)+3*(s-t) ≠ 0)
    (hrow : ∀ i c, (∑ b, slice F t i b c * Y i b) = 0)
    (hcol : ∀ i b, (∑ c, slice F s i b c * Y i c) = 0) :
    ∀ i b c, F i b c = 0 := by
  let G := slice F t
  let A := 1+3*t
  let B := s-t
  have r0 (c : Fin 2) : G 0 0 c = 0 := by
    simpa [G, Fin.sum_univ_two, Y] using hrow 0 c
  have r1 (c : Fin 2) : G 1 1 c = 0 := by
    simpa [G, Fin.sum_univ_two, Y] using hrow 1 c
  have r2 (c : Fin 2) : G 2 1 c = -G 2 0 c := by
    have hh : G 2 0 c + G 2 1 c = 0 := by
      simpa [G, Fin.sum_univ_two, Y] using hrow 2 c
    linear_combination hh
  have hc (i : Fin 3) (b : Fin 2) :
      (∑ c, (A*G i b c + B*(∑ j, G j b c)) * Y i c) = 0 := by
    simp only [A, B, G, ← slice_change, mul_assoc, ← Finset.mul_sum, hcol, mul_zero]
  have h00 := hc 0 0
  have h01 := hc 0 1
  have h10 := hc 1 0
  have h11 := hc 1 1
  have h20 := hc 2 0
  have h21 := hc 2 1
  simp [Fin.sum_univ_two, Fin.sum_univ_three, Y, r0, r1, r2] at h00 h01 h10 h11 h20 h21
  obtain ⟨ha,hb,hc',hd,he,hf⟩ :=
    six_zero A B (G 0 1 0) (G 0 1 1) (G 1 0 0) (G 1 0 1)
      (G 2 0 0) (G 2 0 1) ht hB hAB hD
      (mul_eq_zero.mpr h00) (by linear_combination h01)
      (by linear_combination h10) (by simpa only [sub_eq_add_neg] using
        (mul_eq_zero.mpr h11 : B * (G 0 1 1 + -G 2 0 1) = 0))
      (by linear_combination h20) (by linear_combination h21)
  have hG : ∀ i b c, G i b c = 0 := by
    intro i b c
    fin_cases i <;> fin_cases b <;> fin_cases c <;> simp_all
  intro i b c
  exact slice_zero F t ht b c (fun j => hG j b c) i

/-- On the diagonal the first arms remove the symmetric entries. -/
private theorem diagonal_zero (F : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (t : ℂ) (ht : 1+3*t ≠ 0)
    (hrad : ∀ i l, (∑ b, ∑ c, F i b c * Y l b * Y l c) = 0)
    (hrow : ∀ i c, (∑ b, slice F t i b c * Y i b) = 0) :
    ∀ i b c, F i b c = 0 := by
  have h00 (i : Fin 3) : F i 0 0 = 0 := by
    simpa [Fin.sum_univ_two, Y] using hrad i 0
  have h11 (i : Fin 3) : F i 1 1 = 0 := by
    simpa [Fin.sum_univ_two, Y] using hrad i 1
  have h10 (i : Fin 3) : F i 1 0 = -F i 0 1 := by
    have hh := hrad i 2
    simp [Fin.sum_univ_two, Y, h00, h11] at hh
    linear_combination hh
  have g00 (i : Fin 3) : slice F t i 0 0 = 0 := by simp [slice, h00]
  have g10 (i : Fin 3) : slice F t i 1 0 = -slice F t i 0 1 := by
    simp only [slice, h10, neg_mul, Finset.sum_neg_distrib]
  have hs : ∀ i, slice F t i 0 1 = 0 := by
    intro i
    fin_cases i
    · simpa [Fin.sum_univ_two, Y] using hrow 0 1
    · have hh := hrow 1 0
      simpa [Fin.sum_univ_two, Y, g10] using hh
    · have hh := hrow 2 0
      simpa [Fin.sum_univ_two, Y, g00, g10] using hh
  have h01 := slice_zero F t ht 0 1 hs
  intro i b c
  fin_cases b <;> fin_cases c <;> simp_all

private def unit (n : ℕ) (i j : Fin n) : ℂ := if j=i then 1 else 0

private def pad {g : ℕ} (h : Fin g) (v : Fin 2 → ℂ) (j : Fin g × Fin 2) : ℂ :=
  if j.1=h then v j.2 else 0

private lemma sum_pad {g : ℕ} (h : Fin g) (v : Fin 2 → ℂ)
    (f : Fin g × Fin 2 → ℂ) :
    (∑ j, f j * pad h v j) = ∑ b, f (h,b) * v b := by
  rw [Fintype.sum_prod_type]
  calc
    (∑ j : Fin g, ∑ b : Fin 2, f (j,b) * pad h v (j,b)) =
        ∑ j : Fin g, if j=h then ∑ b : Fin 2, f (j,b)*v b else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=h <;> simp [pad, hj]
    _ = _ := by simp

/-- Evaluate a tensor on two supported long factors, reducing to its cell. -/
private lemma eval_blocks {g : ℕ}
    (F : Fin 3 × (Fin g × Fin 2) × (Fin g × Fin 2) → ℂ)
    (x : Fin 3 → ℂ) (h j : Fin g) (y z : Fin 2 → ℂ) :
    eval3 F x (pad h y) (pad j z) =
      ∑ i : Fin 3, ∑ b : Fin 2, ∑ c : Fin 2, F (i,(h,b),(j,c))*x i*y b*z c := by
  unfold eval3
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    (∑ u : Fin g × Fin 2, ∑ v : Fin g × Fin 2,
      F (i,u,v)*x i*pad h y u*pad j z v) =
        ∑ u : Fin g × Fin 2, ∑ c : Fin 2, F (i,u,(j,c))*x i*pad h y u*z c := by
      apply Finset.sum_congr rfl
      intro u _
      exact sum_pad j z (fun v => F (i,u,v)*x i*pad h y u)
    _ = ∑ c : Fin 2, ∑ u : Fin g × Fin 2, F (i,u,(j,c))*x i*pad h y u*z c := Finset.sum_comm
    _ = ∑ c : Fin 2, ∑ b : Fin 2, F (i,(h,b),(j,c))*x i*y b*z c := by
      apply Finset.sum_congr rfl
      intro c _
      calc
        (∑ u : Fin g × Fin 2, F (i,u,(j,c))*x i*pad h y u*z c) =
            ∑ u : Fin g × Fin 2, (F (i,u,(j,c))*x i*z c)*pad h y u := by
          apply Finset.sum_congr rfl
          intro u _
          ring
        _ = ∑ b : Fin 2, (F (i,(h,b),(j,c))*x i*z c)*y b :=
          sum_pad h y (fun u => F (i,u,(j,c))*x i*z c)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = _ := Finset.sum_comm

private def Xnat {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) : ℕ :=
  (if i=t.2 then 1 else 0) + t.1.val

private def Ynat {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) : ℕ :=
  if j.1=t.1 then (if t.2=2 ∨ t.2.val=j.2.val then 1 else 0) else 0

private def X {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) : ℂ := Xnat t i
private def Z {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) : ℂ := Ynat t j

private lemma X_shear {g : ℕ} (t : Fin g × Fin 3) (i : Fin 3) :
    X t i = shear (t.1.val : ℂ) i t.2 := by
  simp [X, Xnat, shear, Nat.cast_add, Nat.cast_ite]

private lemma Z_pad {g : ℕ} (t : Fin g × Fin 3) (j : Fin g × Fin 2) :
    Z t j = pad t.1 (Y t.2) j := by
  simp [Z, Ynat, pad, Y, Nat.cast_ite]

private lemma product_conormal_zero (g : ℕ)
    (F : Fin 3 × (Fin g × Fin 2) × (Fin g × Fin 2) → ℂ)
    (hF : Conormal (X (g:=g)) Z Z F) : F=0 := by
  rcases hF with ⟨hr,hy,hz⟩
  funext q
  obtain ⟨i,⟨h,b⟩,⟨j,c⟩⟩ := q
  let f : Fin 3 → Fin 2 → Fin 2 → ℂ := fun l b c => F (l,(h,b),(j,c))
  have row (l : Fin 3) (d : Fin 2) :
      (∑ b, slice f (h.val : ℂ) l b d * Y l b) = 0 := by
    have H := hz (h,l) (pad j (unit 2 d))
    have hx : X (h,l) = fun i => shear (h.val : ℂ) i l := funext (X_shear (h,l))
    have hy' : Z (h,l) = pad h (Y l) := funext (Z_pad (h,l))
    rw [hx,hy',eval_blocks] at H
    simp only [unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at H
    rw [Finset.sum_comm] at H
    simpa only [slice, Finset.sum_mul, f] using H
  have col (l : Fin 3) (d : Fin 2) :
      (∑ c, slice f (j.val : ℂ) l d c * Y l c) = 0 := by
    have H := hy (j,l) (pad h (unit 2 d))
    have hx : X (j,l) = fun i => shear (j.val : ℂ) i l := funext (X_shear (j,l))
    have hz' : Z (j,l) = pad j (Y l) := funext (Z_pad (j,l))
    rw [hx,hz',eval_blocks] at H
    fin_cases d <;>
      (simp [unit, slice, f, Fin.sum_univ_two, Fin.sum_univ_three] at H ⊢
       linear_combination H)
  have ht : 1+3*(h.val : ℂ) ≠ 0 := by
    exact_mod_cast (show (1+3*h.val : ℕ) ≠ 0 by omega)
  by_cases he : h=j
  · have rad (l k : Fin 3) : (∑ b, ∑ c, f l b c * Y k b * Y k c) = 0 := by
      have H := hr (h,k) (unit 3 l)
      have hy' : Z (h,k) = pad h (Y k) := funext (Z_pad (h,k))
      rw [hy',eval_blocks] at H
      simp only [unit, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_irrel] at H
      simpa [f, he] using H
    exact diagonal_zero f (h.val : ℂ) ht rad row i b c
  · have hB : (j.val : ℂ)-(h.val : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro hh
      apply he
      apply Fin.ext
      exact_mod_cast hh.symm
    have hAB : (1+3*(h.val : ℂ))+((j.val : ℂ)-(h.val : ℂ)) ≠ 0 := by
      have hn : (1+2*(h.val : ℂ)+(j.val : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1+2*h.val+j.val : ℕ) ≠ 0 by omega)
      convert hn using 1
      ring
    have hD : 2*(1+3*(h.val : ℂ))+3*((j.val : ℂ)-(h.val : ℂ)) ≠ 0 := by
      have hn : (2+3*(h.val : ℂ)+3*(j.val : ℂ)) ≠ 0 := by
        exact_mod_cast (show (2+3*h.val+3*j.val : ℕ) ≠ 0 by omega)
      convert hn using 1
      ring
    exact cross_zero f (h.val : ℂ) (j.val : ℂ) ht hB hAB hD row col i b c

/-- Exact three-arm witness at 3g points for every width 2g. -/
theorem spans_product (g : ℕ) :
    ∀ T : Fin 3 → (Fin g × Fin 2) → (Fin g × Fin 2) → ℂ,
      ∃ u : (Fin g × Fin 3) → Fin 3 → ℂ,
      ∃ v : (Fin g × Fin 3) → (Fin g × Fin 2) → ℂ,
      ∃ w : (Fin g × Fin 3) → (Fin g × Fin 2) → ℂ,
        ∀ i j k, T i j k = ∑ t : Fin g × Fin 3,
          (u t i*(Z t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Z t j*w t k)) := by
  exact spans_of_conormal_zero X Z Z (product_conormal_zero g)

/-- Bounded witness with exactly the required original index types and
quantifier order; g is positive, and both long widths are 2g. -/
theorem bounded_even (g : ℕ) (hg : 0<g) :
    let m := 2*g
    let r := 3*g
    let D := 2*(3*m*m)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 3 → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin 3 → ℂ, ∃ v w : Fin r → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  dsimp only
  let D := 2*(3*(2*g)*(2*g))+1
  let e : Fin (2*g) ≃ Fin g × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let f : Fin (3*g) ≃ Fin g × Fin 3 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have hD : g<D := by
    dsimp [D]
    nlinarith [Nat.one_le_iff_ne_zero.mpr (by omega : g ≠ 0)]
  have hx (t : Fin g × Fin 3) (i : Fin 3) : Xnat t i < D := by
    have hh := t.1.isLt
    unfold Xnat
    split <;> omega
  have hy (t : Fin g × Fin 3) (j : Fin g × Fin 2) : Ynat t j < D := by
    unfold Ynat
    split
    · split <;> omega
    · exact lt_of_le_of_lt (Nat.zero_le g) hD
  refine ⟨fun t i => ⟨Xnat (f t) i, hx (f t) i⟩,
    fun t j => ⟨Ynat (f t) (e j), hy (f t) (e j)⟩,
    fun t k => ⟨Ynat (f t) (e k), hy (f t) (e k)⟩, ?_⟩
  intro T
  obtain ⟨u,v,w,H⟩ := spans_product g (fun i j k => T i (e.symm j) (e.symm k))
  refine ⟨fun t i => u (f t) i, fun t j => v (f t) (e j),
    fun t k => w (f t) (e k), ?_⟩
  intro i j k
  have h := H i (e j) (e k)
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (f.sum_comp (fun t => u t i*(Z t (e j)*Z t (e k))+
    X t i*(v t (e j)*Z t (e k))+X t i*(Z t (e j)*w t (e k)))).symm

private lemma rank_even (g : ℕ) (hg : 0<g) :
    (3*(2*g)*(2*g)) ⌈/⌉ (3+2*g+2*g-2) = 3*g := by
  have hden : 3+2*g+2*g-2 = 4*g+1 := by omega
  rw [hden]
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by omega : 0<4*g+1)).mpr
    nlinarith
  · by_contra! h
    have hh : (3*(2*g)*(2*g)) ⌈/⌉ (4*g+1) ≤ 3*g-1 := by omega
    have hm := (ceilDiv_le_iff_le_mul (by omega : 0<4*g+1)).mp hh
    have he : 3*g-1+1=3*g := by omega
    nlinarith

/-- The complete first-axis-three component of the official H2, in its
literal bounded-coordinate formulation. The odd-square exclusion is retained. -/
theorem official_three (m : ℕ) (hm : 3 ≤ m)
    (hexc : ∀ p : ℕ, (3,m,m) ≠ (3,2*p+1,2*p+1)) :
    let r := 3*m*m ⌈/⌉ (3+m+m-2)
    let D := 2*(3*m*m)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y z : Fin r → Fin m → Fin D,
      ∀ T : Fin 3 → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin 3 → ℂ, ∃ v w : Fin r → Fin m → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  have he : m=2*(m/2) := by
    by_contra hh
    have hodd : m=2*(m/2)+1 := by omega
    exact hexc (m/2) (by rw [← hodd])
  let g := m/2
  have hmg : m=2*g := he
  have hg : 0<g := by omega
  -- rewrite only the ambient width, not the definition of g.
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m=2*h := ⟨g,hmg⟩
  have hh : 0<h := by omega
  dsimp only
  rw [rank_even h hh]
  exact bounded_even h hh


end ResearchVerification.Friedland.ThreeSliceAllWidths

end

-- ResearchVerification.Friedland.SquareWidthAnchors
section


/-! The arithmetic width-two anchor reduction for the literal Friedland H2.
The rank inequalities and finite cutoff are unconditional. The final
width induction deliberately retains the geometric growth implication and
the finite seed witnesses as hypotheses. -/

namespace ResearchVerification.Friedland.SquareWidthAnchors

open scoped Nat BigOperators

def expected (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)

/-- The expected point count can grow by at most a when both long axes grow by two. -/
theorem expected_step_le (a m : ℕ) (ha : 2 ≤ a) (hm : 0 < m) :
    expected a (m+2) ≤ expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  let r := expected (b+2) m
  have hd : b+2*m > 0 := by omega
  have hd' : b+2*m+4 > 0 := by omega
  have hden : b+2+m+m-2 = b+2*m := by omega
  have hden' : b+2+(m+2)+(m+2)-2 = b+2*m+4 := by omega
  have h : (b+2)*m*m ≤ r*(b+2*m) := by
    dsimp [r, expected]
    rw [hden]
    simpa only [Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul hd).mp (le_refl ((b+2)*m*m ⌈/⌉ (b+2*m)))
  unfold expected at ⊢
  rw [hden']
  change (b+2)*(m+2)*(m+2) ⌈/⌉ (b+2*m+4) ≤ r+(b+2)
  apply (ceilDiv_le_iff_le_mul hd').mpr
  have hc : (b+2)*(m+2)*(m+2)*(b+2*m) ≤
      (r+(b+2))*(b+2*m+4)*(b+2*m) := by
    calc
      _ ≤ (b+2)*(m+2)*(m+2)*(b+2*m)+(b+2)*b*b := Nat.le_add_right _ _
      _ = ((b+2)*m*m+(b+2)*(b+2*m))*(b+2*m+4) := by ring
      _ ≤ (r*(b+2*m)+(b+2)*(b+2*m))*(b+2*m+4) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)
      _ = _ := by ring
  by_contra! hbad
  have hbad' : (r+(b+2))*(b+2*m+4) < (b+2)*(m+2)*(m+2) := by
    simpa only [Nat.mul_comm] using hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hbad' hd)

/-- Exact rounding with a positive correction of at most one denominator. -/
theorem ceil_of_small_correction (N L C D : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hCD : C ≤ D) (hEq : 4*N = L*D+C) :
    N ⌈/⌉ D = L/4+1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hD).mpr
    have hgap : L+1 ≤ 4*(L/4+1) := by omega
    have h1 : 4*N ≤ 4*((L/4+1)*D) := by
      calc
        _ = L*D+C := hEq
        _ ≤ L*D+D := Nat.add_le_add_left hCD _
        _ = (L+1)*D := by ring
        _ ≤ (4*(L/4+1))*D := Nat.mul_le_mul_right D hgap
        _ = _ := by ring
    rw [Nat.mul_comm D (L/4+1)]
    omega
  · by_contra! hn
    have hr : N ⌈/⌉ D ≤ L/4 := by omega
    have hN := (ceilDiv_le_iff_le_mul hD).mp hr
    rw [Nat.mul_comm D (L/4)] at hN
    have hgap : 4*(L/4) ≤ L := by omega
    have h1 : 4*N ≤ L*D := by
      calc
        _ ≤ 4*(L/4*D) := Nat.mul_le_mul_left 4 hN
        _ = (4*(L/4))*D := by ring
        _ ≤ L*D := Nat.mul_le_mul_right D hgap
    omega

/-- For a=b+2 and m=a+k this is the exact quotient formula in the
eventual tail, not a numerical approximation to the ceiling. -/
theorem expected_tail_formula (b k : ℕ) (hb : 0 < b)
    (h : (b+2)*b*b ≤ b+2*(b+2+k)) :
    expected (b+2) (b+2+k) = ((b+2)*(b+4+2*k))/4+1 := by
  unfold expected
  have hd : b+2+(b+2+k)+(b+2+k)-2 = b+2*(b+2+k) := by omega
  rw [hd]
  apply ceil_of_small_correction _ _ ((b+2)*b*b) _
  · omega
  · positivity
  · exact h
  · ring

/-- In the explicit tail the increase is exactly a. -/
theorem expected_step_eq_of_tail (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m)
    (h : a*(a-2)*(a-2) ≤ a-2+2*m) :
    expected a (m+2) = expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  have hb : 0 < b := by omega
  have hc : (b+2)*b*b ≤ b+2*(b+2+k) := by
    simpa only [Nat.add_sub_cancel] using h
  have hc' : (b+2)*b*b ≤ b+2*(b+2+(k+2)) := by omega
  have hw : b+2+k+2 = b+2+(k+2) := by omega
  rw [hw, expected_tail_formula b (k+2) hb hc', expected_tail_formula b k hb hc]
  rw [show (b+2)*(b+4+2*(k+2)) = (b+2)*(b+4+2*k)+4*(b+2) by ring]
  omega

/-- The actual expected point count meets the arithmetic threshold of the
width-two border theorem. This does not assert the geometric border theorem. -/
theorem expected_border_budget (a m : ℕ) (ha : 2 ≤ a) (hm : a ≤ m) :
    a*(2*m-a+2) ≤ 4*expected a m := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  let D := b+2*(b+2+k)
  let r := expected (b+2) (b+2+k)
  have hD : 0<D := by
    dsimp [D]
    omega
  have hd : b+2+(b+2+k)+(b+2+k)-2 = D := by
    dsimp [D]
    omega
  have hn : (b+2)*(b+2+k)*(b+2+k) ≤ D*r := by
    dsimp [r, expected]
    rw [hd]
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hmul : ((b+2)*(b+4+2*k))*D ≤ (4*r)*D := by
    calc
      _ ≤ ((b+2)*(b+4+2*k))*D + (b+2)*b*b := Nat.le_add_right _ _
      _ = 4*((b+2)*(b+2+k)*(b+2+k)) := by
        dsimp [D]
        ring
      _ ≤ 4*(D*r) := Nat.mul_le_mul_left 4 hn
      _ = _ := by ring
  have h : 2*(b+2+k)-(b+2)+2 = b+4+2*k := by omega
  rw [h]
  change (b+2)*(b+4+2*k) ≤ 4*r
  by_contra! hbad
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hbad hD)

/-- Exact seeds on both parities: either of the first two widths, or a
strictly smaller increase than a relative to the preceding width. -/
def Anchor (a m : ℕ) : Prop :=
  a ≤ m ∧ (m < a+2 ∨ expected a m < expected a (m-2)+a)

/-- A coarse explicit bound on every required seed, valid uniformly in a.
A sharper bound is unnecessary for the induction. -/
theorem anchor_bounded (a m : ℕ) (ha : 3 ≤ a) (hs : Anchor a m) :
    m ≤ a+a*(a-2)*(a-2)+1 := by
  by_contra! hn
  have hp : a ≤ m-2 := by omega
  have hc : a*(a-2)*(a-2) ≤ a-2+2*(m-2) := by omega
  have he := expected_step_eq_of_tail a (m-2) ha hp hc
  have hw : m-2+2=m := by omega
  rw [hw] at he
  rcases hs.2 with h | h <;> omega

/-- Exact two-parity induction from the finite anchor set. -/
theorem all_widths_of_anchors (a : ℕ) (ha : 3 ≤ a) (P : ℕ → Prop)
    (hseed : ∀ m, Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → P m)
    (hstep : ∀ m, a ≤ m → expected a (m+2) = expected a m+a → P m → P (m+2)) :
    ∀ m, a ≤ m → P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ham
    by_cases hs : Anchor a m
    · exact hseed m hs (anchor_bounded a m ha hs)
    · have hm : a+2 ≤ m := by
        by_contra! hh
        exact hs ⟨ham, Or.inl hh⟩
      have hp : a ≤ m-2 := by omega
      have hw : m-2+2=m := by omega
      have hle := expected_step_le a (m-2) (by omega) (by omega)
      rw [hw] at hle
      have hge : expected a (m-2)+a ≤ expected a m := by
        by_contra! hh
        exact hs ⟨ham, Or.inr hh⟩
      have he : expected a (m-2+2) = expected a (m-2)+a := by
        rw [hw]
        exact le_antisymm hle hge
      have H := hstep (m-2) hp he (ih (m-2) (by omega) hp)
      rwa [hw] at H

/-- The actual bounded integer factors, chosen before the arbitrary tensor.
This is the literal conclusion of the registered H2, not just a rank bound. -/
def BoundedSquare (a m : ℕ) : Prop :=
  let r := expected a m
  let D := 2*(a*m*m)+1
  ∃ x : Fin r → Fin a → Fin D,
  ∃ y : Fin r → Fin m → Fin D,
  ∃ z : Fin r → Fin m → Fin D,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin m → ℂ,
      ∃ w : Fin r → Fin m → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- This is the exact target of H2 in the merged upstream reduction.
Only the a=3 component is supplied unconditionally here. -/
theorem literal_h2_of_finite_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m)
    (hstep : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≤ m →
      expected a (m+2) = expected a m+a → BoundedSquare a m → BoundedSquare a (m+2)) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  intro a m ha ham _ hexc h5 h6 h7
  by_cases he : a=3
  · subst a
    exact ThreeSliceAllWidths.official_three m ham hexc
  · have h4 : 4 ≤ a := by omega
    exact all_widths_of_anchors a ha (BoundedSquare a) (fun n => hseed a n h4 h5 h6 h7)
      (fun n => hstep a n h4 h5 h6 h7) m ham


end ResearchVerification.Friedland.SquareWidthAnchors

end

-- ResearchVerification.Friedland.GenericSquareGrowth
section




/-! Exact coordinate transport for the width-two growth argument.
A complex witness is converted to the literal bounded integer statement
only after the entire three-arm tangent is shown surjective. -/

namespace ResearchVerification.Friedland.GenericSquareGrowth

open GroupedCollisionGlue TensorBorderGlue
open scoped BigOperators
open MvPolynomial

variable {A B R : Type} [Fintype R]

def Spans (A B R : Type) [Fintype R] : Prop :=
  ∃ X : R → A → ℂ, ∃ Y Z : R → B → ℂ,
    ∀ T : A → B → B → ℂ,
      ∃ u : R → A → ℂ, ∃ v w : R → B → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(Y t j*Z t k)+
          X t i*(v t j*Z t k)+X t i*(Y t j*w t k))

/-- Exact reindexing of the points and all tensor coordinates. -/
theorem reindex {A' B' R' : Type} [Fintype R']
    (ea : A' ≃ A) (eb : B' ≃ B) (er : R' ≃ R)
    (hs : Spans A B R) : Spans A' B' R' := by
  obtain ⟨X,Y,Z,h⟩ := hs
  refine ⟨fun t i => X (er t) (ea i), fun t j => Y (er t) (eb j),
    fun t k => Z (er t) (eb k), ?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := h (fun i j k => T (ea.symm i) (eb.symm j) (eb.symm k))
  refine ⟨fun t i => u (er t) (ea i), fun t j => v (er t) (eb j),
    fun t k => w (er t) (eb k), ?_⟩
  intro i j k
  have H := ht (ea i) (eb j) (eb k)
  simp only [Equiv.symm_apply_apply] at H
  exact H.trans (er.sum_comp (fun t => u t (ea i)*(Y t (eb j)*Z t (eb k))+
    X t (ea i)*(v t (eb j)*Z t (eb k))+X t (ea i)*(Y t (eb j)*w t (eb k)))).symm

section Matrix

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Surjectivity of the actual tangent matrix gives the original sum. -/
theorem spans_of_matrix (X : R → A → ℂ) (Y Z : R → B → ℂ)
    (hs : Function.Surjective (tangent X Y Z).mulVec) : Spans A B R := by
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨w,hw⟩ := hs (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i), fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)

/-- An old span witness gives precisely the interior submatrix witness
in the shared polynomial parameter space. -/
theorem base_of_spans {H S : Type} [Fintype H] [DecidableEq H] [Fintype S]
    (hs : Spans A B R) : BaseWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S) := by
  obtain ⟨X,Y,Z,h⟩ := hs
  let x : Param A B H R S → ℂ := fun p => match p with
    | .inl (t,.inl i) => X t i
    | .inl (t,.inr (.inl j)) => Y t j
    | .inl (t,.inr (.inr k)) => Z t k
    | .inr _ => 0
  have hm : ((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)).submatrix
      oldRow oldCol).map (eval x) = tangent X Y Z := by
    ext ⟨i,j,k⟩ ⟨t,d⟩
    rcases d with i'|j'|k'
    · by_cases he : i'=i <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,yp,zp,x,he]
    · by_cases he : j'=j <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,xp,zp,x,he]
    · by_cases he : k'=k <;>
        simp [Matrix.map_apply,Matrix.submatrix_apply,fullMatrix,oldRow,oldCol,
          tangent,xp,yp,x,he]
  refine ⟨x,?_⟩
  rw [hm]
  intro T
  obtain ⟨u,v,w,hu⟩ := h (fun i j k => T (i,j,k))
  let q : OldCol A B R → ℂ := fun (t,d) => d.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨q,?_⟩
  funext p
  obtain ⟨i,j,k⟩ := p
  rw [matrix_action]
  exact (hu i j k).symm

/-- General one-step growth, with no compatibility hypothesis on the
initial separate base and border specializations. -/
theorem grow_spans {H S : Type} [Fintype H] [DecidableEq H] [Fintype S]
    (hb : Spans A B R)
    (hr : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    Spans A (Axis B H) (Pt R S) := by
  obtain ⟨x,hx⟩ := TensorBorderGlue.grow (base_of_spans hb) hr
  rw [evaluate_full] at hx
  exact spans_of_matrix _ _ _ hx

end Matrix

/-- Conversion of the exact bounded square to a complex span. -/
theorem spans_of_bounded (a m : ℕ) (hs : SquareWidthAnchors.BoundedSquare a m) :
    Spans (Fin a) (Fin m) (Fin (SquareWidthAnchors.expected a m)) := by
  obtain ⟨x,y,z,h⟩ := hs
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val,h⟩

/-- Conversion back to the exact original integer-grid witness. -/
theorem bounded_of_spans (a m : ℕ)
    (hs : Spans (Fin a) (Fin m) (Fin (SquareWidthAnchors.expected a m))) :
    SquareWidthAnchors.BoundedSquare a m :=
  BoundedGrid.bounded_of_witness hs


end ResearchVerification.Friedland.GenericSquareGrowth

end

-- ResearchVerification.Friedland.SquareH2.ModularKernelLift
section



/-! Lift an exact modular zero-kernel test on the actual transposed
integer tangent to the characteristic-zero spanning statement. -/
namespace ResearchVerification.Friedland.SquareH2.ModularKernelLift

open Matrix GroupedCollisionGlue
open scoped BigOperators

theorem surjective {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (hk : ∀ v : Q → ZMod 1009,
      (A.map (Int.castRingHom (ZMod 1009))).mulVec v=0 → v=0) :
    Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let M : Matrix Q D (ZMod 1009) := A.transpose.map (Int.castRingHom (ZMod 1009))
  have hind : LinearIndependent (ZMod 1009) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf q
    have hh : (A.map (Int.castRingHom (ZMod 1009))).mulVec f=0 := by
      funext d
      simpa [M,Matrix.row,Matrix.mulVec,dotProduct,Matrix.map_apply,
        Matrix.transpose_apply,mul_comm] using congrFun hf d
    exact congrFun (hk f hh) q
  have hdim : Module.finrank (ZMod 1009) (LinearMap.range M.mulVecLin) =
      Module.finrank (ZMod 1009) (Q → ZMod 1009) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  have hs : Function.Surjective M.mulVec :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)
  choose v hv using fun q : Q => hs (fun i => if i=q then 1 else 0)
  let B : Matrix D Q ℤ := fun d q => (v q d).val
  have hB (d : D) (q : Q) : (B.map (Int.castRingHom (ZMod 1009))) d q=v q d := by
    change (((v q d).val : ℤ) : ZMod 1009)=v q d
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply modular_right_inverse_lift 1009 A.transpose B
  ext i j
  simp only [Matrix.mul_apply,hB]
  have H := congrFun (hv j) i
  simpa [M,Matrix.mulVec,dotProduct,Matrix.one_apply] using H

theorem transport {Q D I J : Type} [Fintype D] [Fintype J]
    (M : Matrix I J ℂ) (A : Matrix D Q ℤ)
    (e : Q ≃ I) (c : D ≃ J)
    (he : ∀ i j,M (e i) (c j)=(A j i:ℂ))
    (hs : Function.Surjective (A.transpose.map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective M.mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T (e q))
  refine ⟨fun j => v (c.symm j),?_⟩
  funext i
  obtain ⟨q,rfl⟩ := e.surjective i
  change (∑ j,M (e q) j*v (c.symm j))=T (e q)
  rw [← c.sum_comp (fun j => M (e q) j*v (c.symm j))]
  simp only [Equiv.symm_apply_apply,he]
  exact congrFun hv q


end ResearchVerification.Friedland.SquareH2.ModularKernelLift

end

-- ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel
section



/-! The head/core decomposition is a literal partition of the
coordinates of one original integer matrix, not a rank assumption. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel

open Matrix
open scoped BigOperators
abbrev F := ZMod 1009

abbrev Coord (h b c p w : ℕ) :=
  Fin c ⊕ ((Fin h × Fin b) ⊕ (Fin p × Fin w))

def headCol {h b c p w : ℕ} (i : Fin h) (j : Fin (b+c)) : Coord h b c p w :=
  match (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with
  | .inl k => .inr (.inl (i,k))
  | .inr k => .inl k

theorem headCol_injective {h b c p w : ℕ} (i : Fin h) :
    Function.Injective (headCol (b:=b) (c:=c) (p:=p) (w:=w) i) := by
  intro j k H
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  apply e.symm.injective
  change (match e.symm j with
    | .inl u => (Sum.inr (Sum.inl (i,u)) : Coord h b c p w)
    | .inr u => Sum.inl u) =
    (match e.symm k with
    | .inl u => Sum.inr (Sum.inl (i,u))
    | .inr u => Sum.inl u) at H
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp_all

theorem restricted_row_zero {K Q D U : Type} [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype U] (A : Matrix D Q K) (e : U → Q) (he : Function.Injective e)
    (d : D) (v : Q → K) (hv : A.mulVec v d=0)
    (hs : ∀ q,q ∉ Set.range e → A d q*v q=0) :
    ∑ j,A d (e j)*v (e j)=0 := by
  classical
  let w : Q → K := fun q => ∑ j : U,if e j=q then v (e j) else 0
  have hprod (q : Q) : A d q*w q=A d q*v q := by
    by_cases hq : q ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hq
      simp [w,he.eq_iff]
    · have hw : w q=0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact if_neg (fun hj => hq ⟨j,hj⟩)
      rw [hw,mul_zero,hs q hq]
  calc
    _ = A.mulVec w d := (TensorBorderGlue.mulVec_column_extension A e
      (fun j => v (e j)) d).symm
    _ = A.mulVec v d := by
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl (fun q _ => hprod q)
    _ = 0 := hv

variable {h b c p w l s t : ℕ} {D : Type}

def coreMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin s → D) :
    Matrix (Fin s) (Fin c) ℤ := fun i j => A (rows i) (.inl j)

def localMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin h → Fin l → D)
    (i : Fin h) : Matrix (Fin l) (Fin (b+c)) ℤ :=
  fun u j => A (rows i u) (headCol i j)

def crossMatrix (A : Matrix D (Coord h b c p w) ℤ) (rows : Fin p → Fin t → D)
    (i : Fin p) : Matrix (Fin t) (Fin w) ℤ :=
  fun u j => A (rows i u) (.inr (.inr (i,j)))

def modM {I J : Type} (A : Matrix I J ℤ) : Matrix I J F :=
  A.map (Int.castRingHom F)

def localVec (v : Fin c → F) (z : Fin b → F) : Fin (b+c) → F :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)

/-- After actual local elimination, the final core system and every
cross sector suffice. The support hypotheses refer to the actual
matrix entries, and are independent of the row-reduction method. -/
theorem global_zero (A : Matrix D (Coord h b c p w) ℤ)
    (cr : Fin s → D) (lr : Fin h → Fin l → D) (xr : Fin p → Fin t → D)
    (hcr : ∀ i q,modM A (cr i) (.inr q)=0)
    (hlb : ∀ i u j k,j≠i → modM A (lr i u) (.inr (.inl (j,k)))=0)
    (hlx : ∀ i u j k,modM A (lr i u) (.inr (.inr (j,k)))=0)
    (hxx : ∀ i u j k,j≠i → modM A (xr i u) (.inr (.inr (j,k)))=0)
    (hlocal : ∀ (v : Fin c → F) (z : Fin h → Fin b → F),
      (modM (coreMatrix A cr)).mulVec v=0 →
      (∀ i,(modM (localMatrix A lr i)).mulVec (localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (hcross : ∀ i (v : Fin w → F),(modM (crossMatrix A xr i)).mulVec v=0 → v=0)
    (f : Coord h b c p w → F) (hf : (modM A).mulVec f=0) : f=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let v : Fin c → F := fun j => f (.inl j)
  let z : Fin h → Fin b → F := fun i j => f (.inr (.inl (i,j)))
  have hc : (modM (coreMatrix A cr)).mulVec v=0 := by
    funext u
    apply restricted_row_zero (modM A) Sum.inl Sum.inl_injective (cr u) f
      (congrFun hf (cr u))
    intro j hj
    cases j with
    | inl j => exact False.elim (hj ⟨j,rfl⟩)
    | inr j => rw [hcr u j,zero_mul]
  have hl (i : Fin h) : (modM (localMatrix A lr i)).mulVec (localVec v (z i))=0 := by
    funext u
    have H := restricted_row_zero (modM A) (headCol i) (headCol_injective i)
      (lr i u) f (congrFun hf (lr i u)) (by
        intro j hj
        cases j with
        | inl k =>
          exact False.elim (hj ⟨finSumFinEquiv (.inr k),by simp [headCol]⟩)
        | inr j =>
          rcases j with ⟨j,k⟩|⟨j,k⟩
          · by_cases e : j=i
            · subst j
              exact False.elim (hj ⟨finSumFinEquiv (.inl k),by simp [headCol]⟩)
            · rw [hlb i u j k e,zero_mul]
          · rw [hlx i u j k,zero_mul])
    have he (j : Fin (b+c)) : f (headCol i j)=localVec v (z i) j := by
      unfold headCol localVec
      rcases hcase : (finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j with u|u <;>
        simp [v,z]
    simpa only [he,Matrix.mulVec,dotProduct,Pi.zero_apply,modM,localMatrix,Matrix.map_apply] using H
  obtain ⟨hv,hz⟩ := hlocal v z hc hl
  have hx (i : Fin p) : (fun j : Fin w => f (.inr (.inr (i,j))))=0 := by
    apply hcross i
    funext u
    apply restricted_row_zero (modM A) (fun j : Fin w => .inr (.inr (i,j)))
      (by intro j k H; simpa using H) (xr i u) f (congrFun hf (xr i u))
    intro j hj
    cases j with
    | inl j =>
      have H := congrFun hv j
      change f (.inl j)=0 at H
      rw [H,mul_zero]
    | inr j =>
      rcases j with ⟨j,k⟩|⟨j,k⟩
      · have H := congrFun (hz j) k
        change f (.inr (.inl (j,k)))=0 at H
        rw [H,mul_zero]
      · by_cases e : j=i
        · subst j
          exact False.elim (hj ⟨k,rfl⟩)
        · rw [hxx i u j k e,zero_mul]
  funext j
  rcases j with j|⟨j,k⟩|⟨j,k⟩
  · exact congrFun hv j
  · exact congrFun (hz j) k
  · exact congrFun (hx j) k

/-- Split a local row at the exact boundary/core coordinate cut. -/
theorem split_row (M : Matrix (Fin l) (Fin (b+c)) F)
    (v : Fin c → F) (z : Fin b → F) (i : Fin l) :
    M.mulVec (localVec v z) i=
      (∑ j : Fin b,M i (finSumFinEquiv (.inl j))*z j)+
      (∑ j : Fin c,M i (finSumFinEquiv (.inr j))*v j) := by
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => M i j*localVec v z j)]
  simp [Fintype.sum_sum_type,localVec,e]

abbrev Tab (l b c : ℕ) := RectangularReplay1009.Table l (b+c)

def reduced (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : List (Fin l × Fin (b+c))) : Tab l b c :=
  RectangularReplay1009.replay (RectangularReplay1009.ofMatrix A) tr

def borderMinor (E : Tab l b c) (rb : Fin b → Fin l) : Matrix (Fin b) (Fin b) ℤ :=
  fun i j => RectangularReplay1009.entry E (rb i) (finSumFinEquiv (.inl j))

def residual (E : Tab l b c) (rr : Fin t → Fin l) : Matrix (Fin t) (Fin c) ℤ :=
  fun i j => RectangularReplay1009.entry E (rr i) (finSumFinEquiv (.inr j))

def stackMinor (C : Matrix (Fin s) (Fin c) ℤ) (E : Fin h → Tab l b c)
    (rr : Fin t → Fin l) (choose : Fin c → Fin s ⊕ (Fin h × Fin t)) :
    Matrix (Fin c) (Fin c) ℤ :=
  fun i j => match choose i with
    | .inl u => C u j
    | .inr (u,v) => residual (E u) rr v j

theorem check_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (tr : List (Fin n × Fin n))
    (hc : CompactElimination1009.check (CompactElimination1009.ofMatrix A) tr=true) :
    IsUnit (modM A) := by
  have H := CompactElimination1009.check_unit (CompactElimination1009.ofMatrix A) tr hc
  rw [CompactElimination1009.asMod_ofMatrix] at H
  exact H

/-- The certificate uses each head replay once conceptually, and then
checks only its border and the one shared residual core stack. -/
theorem local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (tr : Fin h → List (Fin l × Fin (b+c)))
    (rb : Fin b → Fin l) (rr : Fin t → Fin l)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin t))
    (hz : ∀ i u j,RectangularReplay1009.entry (reduced (A i) (tr i)) (rr u)
      (finSumFinEquiv (.inl j)) % 1009=0)
    (hb : ∀ i,IsUnit (modM (borderMinor (reduced (A i) (tr i)) rb)))
    (hs : IsUnit (modM (stackMinor C (fun i => reduced (A i) (tr i)) rr choose)))
    (v : Fin c → F) (z : Fin h → Fin b → F)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let E := fun i => reduced (A i) (tr i)
  have he (i : Fin h) : (RectangularReplay1009.asMod (E i)).mulVec (localVec v (z i))=0 := by
    apply RectangularReplay1009.replay_kernel
    rw [RectangularReplay1009.asMod_ofMatrix]
    exact ha i
  have hres (i : Fin h) (u : Fin t) : (modM (residual (E i) rr)).mulVec v u=0 := by
    have H := congrFun (he i) (rr u)
    rw [split_row] at H
    have H0 : (∑ j : Fin b,RectangularReplay1009.asMod (E i) (rr u)
        (finSumFinEquiv (.inl j))*z i j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hh := hz i u j
      have hval : RectangularReplay1009.asMod (E i) (rr u)
          (finSumFinEquiv (.inl j))=0 := by
        let x : ℤ := RectangularReplay1009.entry (E i) (rr u)
          (finSumFinEquiv (.inl j))
        change (x : F)=0
        have hx : x % 1009=0 := hh
        have hm : ((x % 1009 : ℤ) : ZMod 1009)=(x : ZMod 1009) :=
          ZMod.intCast_mod x 1009
        rw [← hm,hx,Int.cast_zero]
      rw [hval,zero_mul]
    rw [H0,zero_add] at H
    exact H
  have hstack : (modM (stackMinor C E rr choose)).mulVec v=0 := by
    funext i
    cases H : choose i with
    | inl u =>
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using congrFun hc u
    | inr u =>
      rcases u with ⟨j,k⟩
      simpa [modM,stackMinor,Matrix.mulVec,dotProduct,H] using hres j k
  have hv : v=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hs
    rw [hstack,Matrix.mulVec_zero]
  refine ⟨hv,?_⟩
  intro i
  apply Matrix.mulVec_injective_iff_isUnit.mpr (hb i)
  rw [Matrix.mulVec_zero]
  funext j
  have H := congrFun (he i) (rb j)
  rw [split_row,hv] at H
  simpa [modM,borderMinor,Matrix.mulVec,dotProduct,RectangularReplay1009.asMod,E] using H


end ResearchVerification.Friedland.SquareH2.HeadCoreFiniteKernel

end

-- ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
section


/-! Faithful common-core lift. Only the core/border subsystem is
checked at 1009; cross sectors can be checked at a different prime. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreJointLift

open Matrix
open HeadCoreFiniteKernel (modM)
open scoped BigOperators

variable {h b c l s : ℕ}

def localVec {K : Type} (v : Fin c → K) (z : Fin b → K) : Fin (b+c) → K :=
  fun j => Sum.elim z v ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)

def joint {K : Type} [Zero K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    Matrix (Fin s ⊕ (Fin h × Fin l)) (Fin c ⊕ (Fin h × Fin b)) K :=
  fun u j => match u,j with
    | .inl u, .inl j => C u j
    | .inl _, .inr _ => 0
    | .inr (i,u), .inl j => A i u (finSumFinEquiv (.inr j))
    | .inr (i,u), .inr (j,k) =>
        if i=j then A i u (finSumFinEquiv (.inl k)) else 0

theorem joint_map {K L : Type} [Semiring K] [Semiring L]
    (f : K →+* L) (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K) :
    (joint C A).map f=joint (C.map f) (fun i => (A i).map f) := by
  ext u j
  rcases u with u|⟨i,u⟩ <;> rcases j with j|⟨v,k⟩
  · rfl
  · simp [joint,Matrix.map_apply]
  · rfl
  · by_cases H : i=v <;> simp [joint,Matrix.map_apply,H]

theorem core_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (u : Fin s) :
    (joint C A).mulVec f (.inl u)=C.mulVec (fun j => f (.inl j)) u := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,joint]

theorem local_apply {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (i : Fin h) (u : Fin l) :
    (joint C A).mulVec f (.inr (i,u))=
      (A i).mulVec (localVec (fun j => f (.inl j))
        (fun k => f (.inr (i,k)))) u := by
  classical
  let e : Fin b ⊕ Fin c ≃ Fin (b+c) := finSumFinEquiv
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => A i u j*
    localVec (fun j => f (.inl j)) (fun k => f (.inr (i,k))) j)]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,joint,localVec,e,
    ite_mul,add_comm]

theorem kernel {K : Type} [Field K] (C : Matrix (Fin s) (Fin c) K)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) K)
    (H : ∀ (v : Fin c → K) (z : Fin h → Fin b → K),C.mulVec v=0 →
      (∀ i,(A i).mulVec (localVec v (z i))=0) → v=0 ∧ ∀ i,z i=0)
    (f : Fin c ⊕ (Fin h × Fin b) → K) (hf : (joint C A).mulVec f=0) : f=0 := by
  let v : Fin c → K := fun j => f (.inl j)
  let z : Fin h → Fin b → K := fun i j => f (.inr (i,j))
  have hc : C.mulVec v=0 := by
    funext u
    rw [← core_apply C A f u]
    exact congrFun hf (.inl u)
  have ha (i : Fin h) : (A i).mulVec (localVec v (z i))=0 := by
    funext u
    rw [← local_apply C A f i u]
    exact congrFun hf (.inr (i,u))
  obtain ⟨hv,hz⟩ := H v z hc ha
  funext j
  rcases j with j|⟨i,j⟩
  · exact congrFun hv j
  · exact congrFun (hz i) j

theorem complex_kernel {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D]
    (A : Matrix D Q ℤ)
    (H : ∀ v : Q → ZMod 1009,(modM A).mulVec v=0 → v=0)
    (v : Q → ℂ) (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
  classical
  have hs := ModularKernelLift.surjective A H
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hleft : B.transpose*(A.map (Int.castRingHom ℂ))=1 := by
    have hh := congrArg Matrix.transpose hB
    have ht : (A.transpose.map (Int.castRingHom ℂ)).transpose=
        A.map (Int.castRingHom ℂ) := by
      ext i j
      rfl
    rw [Matrix.transpose_mul] at hh
    change B.transpose * (A.transpose.map (Int.castRingHom ℂ)).transpose = (1 : Matrix Q Q ℂ).transpose at hh
    rw [ht,Matrix.transpose_one] at hh
    exact hh
  have hh := congrArg B.transpose.mulVec hv
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh

theorem complex_local_zero (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ)
    (H : ∀ (v : Fin c → ZMod 1009) (z : Fin h → Fin b → ZMod 1009),
      (modM C).mulVec v=0 →
      (∀ i,(modM (A i)).mulVec (HeadCoreFiniteKernel.localVec v (z i))=0) →
      v=0 ∧ ∀ i,z i=0)
    (v : Fin c → ℂ) (z : Fin h → Fin b → ℂ)
    (hc : (C.map (Int.castRingHom ℂ)).mulVec v=0)
    (ha : ∀ i,((A i).map (Int.castRingHom ℂ)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  classical
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  let J := joint C A
  have hJ (f : Fin c ⊕ (Fin h × Fin b) → ZMod 1009) (hf : (modM J).mulVec f=0) :
      f=0 := by
    apply kernel (modM C) (fun i => modM (A i)) H f
    change (J.map (Int.castRingHom (ZMod 1009))).mulVec f=0 at hf
    rw [show J=joint C A from rfl,joint_map] at hf
    exact hf
  let f : Fin c ⊕ (Fin h × Fin b) → ℂ := Sum.elim v (fun p => z p.1 p.2)
  have hf : (J.map (Int.castRingHom ℂ)).mulVec f=0 := by
    rw [show J=joint C A from rfl,joint_map]
    funext u
    rcases u with u|⟨i,u⟩
    · rw [core_apply]
      exact congrFun hc u
    · rw [local_apply]
      exact congrFun (ha i) u
  have hz := complex_kernel J hJ f hf
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun i => by funext j; exact congrFun hz (.inr (i,j))⟩


end ResearchVerification.Friedland.SquareH2.HeadCoreJointLift

end

-- ResearchVerification.Friedland.SquareH2.HeadCoreSupport
section


/-! Common-core/head decomposition for the retained small odd square
certificates. The tests are literal restrictions of the actual tangent
arms on a single shared factor tuple. Local and cross injectivity are
explicit hypotheses; this file does not assert the finite certificates. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreSupport

open GroupedCollisionGlue
open scoped BigOperators

section General

variable {K I B R H : Type*} [Field K] [Fintype I] [Fintype B]

def inside (block : B → Option H) (b : Option H) (j : B) : Prop :=
  block j = none ∨ block j = b

def covered (block : B → Option H) (j k : B) : Prop :=
  block j = none ∨ block k = none ∨ block j = block k

def crossRegion (block : B → Option H) (b c : H) (j k : B) : Prop :=
  block j = some b ∧ block k = some c

noncomputable def cut (P : B → B → Prop) (F : I × B × B → K) :
    I × B × B → K := by
  classical
  exact fun q => if P q.2.1 q.2.2 then F q else 0

noncomputable def restrict (P : B → Prop) (v : B → K) : B → K := by
  classical
  exact fun j => if P j then v j else 0

def Supported (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) : Prop :=
  ∀ t j, ¬ inside block (owner t) j → V t j = 0

/-- One actual local test contains all three pure-point arms in its
head/core support, and the mixed-point arms restricted to that same
support. At b=none it contains the common core itself. -/
def LocalTest (_block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b : Option H)
    (G : I × B × B → K) : Prop :=
  ∀ t, owner t=b ∨ owner t=none →
    (∀ u : I → K, eval3 G u (Y t) (Z t)=0) ∧
    (∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
    (∀ w : B → K, eval3 G (X t) (Y t) w=0)

def CrossTest (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b c : H)
    (G : I × B × B → K) : Prop :=
  (∀ t, owner t=some c → ∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
  (∀ t, owner t=some b → ∀ w : B → K, eval3 G (X t) (Y t) w=0)

omit [Fintype B] in
theorem supported_local (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) (hv : Supported block owner V)
    (t : R) (b : Option H) (ht : owner t=b ∨ owner t=none)
    (j : B) (hj : ¬ inside block b j) : V t j=0 := by
  apply hv t j
  rcases ht with ht|ht
  · simpa only [ht] using hj
  · intro hi
    apply hj
    rw [ht] at hi
    exact Or.inl (hi.elim id id)

theorem local_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (b : Option H) :
    LocalTest block owner X Y Z b
      (cut (fun j k => inside block b j ∧ inside block b k) F) := by
  classical
  intro t ht
  have hY := supported_local block owner Y hy t b ht
  have hZ := supported_local block owner Z hz t b ht
  refine ⟨?_,?_,?_⟩
  · intro u
    calc
      _ = eval3 F u (Y t) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,hj,hk]
        · simp [cut,hj,hk,hZ _ hk]
        · simp [cut,hj,hk,hY _ hj]
        · simp [cut,hj,hk,hY _ hj]
      _ = 0 := hF.1 t u
  · intro v
    calc
      _ = eval3 F (X t) (restrict (inside block b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hZ _ hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.1 t _
  · intro w
    calc
      _ = eval3 F (X t) (Y t) (restrict (inside block b) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hY _ hj]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.2 t _

/-- Once the common core and every head/core region vanish, the two
remaining long-arm equations on an ordered cross sector are literal
original equations with all other terms zero. -/
theorem cross_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (h0 : ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (b c : H) : CrossTest owner X Y Z b c (cut (crossRegion block b c) F) := by
  classical
  constructor
  · intro t ht v
    calc
      _ = eval3 F (X t) (restrict (fun j => block j=some b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : block q.2.1=some b
        · by_cases hk : block q.2.2=some c
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.2=none
            · have hq := h0 q (Or.inr (Or.inl hc))
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hz t q.2.2 (by simp [inside,ht,hc,hk])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hj]
      _ = 0 := hF.2.1 t _
  · intro t ht w
    calc
      _ = eval3 F (X t) (Y t) (restrict (fun k => block k=some c) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hk : block q.2.2=some c
        · by_cases hj : block q.2.1=some b
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.1=none
            · have hq := h0 q (Or.inl hc)
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hy t q.2.1 (by simp [inside,ht,hc,hj])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hk]
      _ = 0 := hF.2.2 t _

/-- The local hypothesis is joint over all heads, not a separate
choice of common-core variables for each head. -/
theorem conormal_zero (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → K,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → K,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0)
    (F : I × B × B → K) (hF : Conormal X Y Z F) : F=0 := by
  classical
  have h0 := hlocal F (local_of_conormal block owner X Y Z hy hz F hF)
  funext q
  by_cases hc : covered block q.2.1 q.2.2
  · exact h0 q hc
  · cases hj : block q.2.1 with
    | none => exact False.elim (hc (Or.inl hj))
    | some b =>
      cases hk : block q.2.2 with
      | none => exact False.elim (hc (Or.inr (Or.inl hk)))
      | some c =>
        have hbc : b≠c := by
          intro he
          subst c
          exact hc (Or.inr (Or.inr (hj.trans hk.symm)))
        have hG := hcross b c hbc (cut (crossRegion block b c) F)
          (by intro v hv; simp [cut,hv])
          (cross_of_conormal block owner X Y Z hy hz F hF h0 b c)
        simpa [cut,crossRegion,hj,hk] using congrFun hG q

end General

-- GenericSquareGrowth.Spans uses Type (universe zero). Preserve the
-- universe-polymorphic local/conormal lemmas above.
variable {I B R : Type} {H : Type*} [Fintype I] [Fintype B]
variable [Fintype R] [DecidableEq I] [DecidableEq B]

theorem spans (block : B → Option H) (owner : R → Option H)
    (X : R → I → ℂ) (Y Z : R → B → ℂ)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → ℂ,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → ℂ,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0) :
    GenericSquareGrowth.Spans I B R := by
  exact ⟨X,Y,Z,spans_of_conormal_zero X Y Z
    (conormal_zero block owner X Y Z hy hz hlocal hcross)⟩


end ResearchVerification.Friedland.SquareH2.HeadCoreSupport

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCrossKernel
section


/-! Algebraic core of a universal width-two ordered cross witness.
The cyclic permutation and its coloring are deliberately parameters here.
Candidate, not compiled or claimed accepted. -/
namespace ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross

theorem cross_kernel_zero {I K : Type*} [Field K]
    (σ : I ≃ I) (s : I → K) (hs : ∀ i, s i ≠ s (σ i))
    (F : I → Fin 2 → Fin 2 → K)
    (hY : ∀ i v, F i 0 v + s i * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + s i * F i u 1 +
      (F (σ i) u 0 + s i * F (σ i) u 1) = 0) :
    F = 0 := by
  have h0 (i : I) (v : Fin 2) : F i 0 v = -(s i * F i 1 v) := by
    linear_combination hY i v
  let P (i : I) (t : K) := F i 1 0 + t * F i 1 1
  have hpair (i : I) : P i (s i) = 0 ∧ P (σ i) (s i) = 0 := by
    have H1 : P i (s i) + P (σ i) (s i) = 0 := hZ i 1
    have H0 := hZ i 0
    rw [h0 i 0, h0 i 1, h0 (σ i) 0, h0 (σ i) 1] at H0
    have H2 : (s (σ i) - s i) * P i (s i) = 0 := by
      dsimp [P] at H1 ⊢
      linear_combination H0 + s (σ i) * H1
    have HP := (mul_eq_zero.mp H2).resolve_left (sub_ne_zero.mpr (hs i).symm)
    have H3 := hZ i 1
    change P i (s i) + P (σ i) (s i) = 0 at H3
    rw [HP, zero_add] at H3
    exact ⟨HP,H3⟩
  have hz1 (i : I) : F i 1 1 = 0 := by
    let j := σ.symm i
    have hj : σ j = i := σ.apply_symm_apply i
    have H1 := (hpair i).1
    have H2 := (hpair j).2
    rw [hj] at H2
    have hne' := hs j
    rw [hj] at hne'
    have hne : s i - s j ≠ 0 := sub_ne_zero.mpr hne'.symm
    have hmul : (s i - s j) * F i 1 1 = 0 := by
      dsimp [P] at H1 H2
      linear_combination H1 - H2
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hz0 (i : I) : F i 1 0 = 0 := by
    have H := (hpair i).1
    dsimp [P] at H
    simpa only [hz1 i, mul_zero, add_zero] using H
  funext i u v
  fin_cases u <;> fin_cases v
  · change F i 0 0 = 0
    rw [h0 i 0, hz0 i, mul_zero, neg_zero]
  · change F i 0 1 = 0
    rw [h0 i 1, hz1 i, mul_zero, neg_zero]
  · exact hz0 i
  · exact hz1 i



/-- Explicit cyclic permutation on every finite index set of size n+2. -/
def nextIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if h : i.val+1<n+2 then ⟨i.val+1,h⟩ else 0

def prevIndex (n : ℕ) (i : Fin (n+2)) : Fin (n+2) :=
  if i.val=0 then ⟨n+1,by omega⟩ else ⟨i.val-1,by omega⟩

def cycle (n : ℕ) : Fin (n+2) ≃ Fin (n+2) where
  toFun := nextIndex n
  invFun := prevIndex n
  left_inv := by
    intro i
    apply Fin.ext
    unfold nextIndex prevIndex
    split <;> rename_i hi
    · change (if i.val+1=0 then n+1 else i.val+1-1)=i.val
      rw [if_neg (by omega : i.val+1≠0)]
      simp
    · simp only [Fin.val_zero,if_true,Fin.val_mk]
      omega
  right_inv := by
    intro i
    apply Fin.ext
    unfold prevIndex nextIndex
    split <;> rename_i hi
    · change (if h : n+1+1<n+2 then (⟨n+1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_neg (by omega : ¬n+1+1<n+2)]
      simp [hi]
    · change (if h : i.val-1+1<n+2 then (⟨i.val-1+1,h⟩ : Fin (n+2)) else 0).val = i.val
      rw [dif_pos (by omega : i.val-1+1<n+2)]
      change i.val-1+1=i.val
      omega

theorem cycle_ne (n : ℕ) (i : Fin (n+2)) : i≠cycle n i := by
  intro h
  have H := congrArg Fin.val h
  change i.val=(nextIndex n i).val at H
  unfold nextIndex at H
  split at H
  · change i.val=i.val+1 at H
    omega
  · change i.val=0 at H
    omega

/-- The scalar coloring needed for all complex two-head blocks,
with no finite check or size-dependent certificate. -/
theorem complex_cycle_kernel (n : ℕ) (F : Fin (n+2) → Fin 2 → Fin 2 → ℂ)
    (hY : ∀ i v, F i 0 v + (i.val:ℂ) * F i 1 v = 0)
    (hZ : ∀ i u, F i u 0 + (i.val:ℂ) * F i u 1 +
      (F (cycle n i) u 0 + (i.val:ℂ) * F (cycle n i) u 1) = 0) :
    F = 0 := by
  apply cross_kernel_zero (cycle n) (fun i => (i.val:ℂ)) _ F hY hZ
  intro i h
  apply cycle_ne n i
  apply Fin.ext
  exact Nat.cast_injective h


end ResearchVerification.Friedland.SquareH2.UniversalTwoHeadCross

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionFieldPolynomialTransfer
section


/-! Final characteristic transfer for the actual integer-polynomial
tangent family. No rational lifting of individual modular pivots or
kernel bases. The auxiliary right-inverse variables are only used to
obtain a complex witness; the existing quadratic-grid theorem
supplies the original, smaller factor grid. Staged Lean candidate. -/

namespace ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer

open Matrix MvPolynomial
open scoped BigOperators

section Specialization
variable {F : Type} [Field F]

theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P F)) (x₀ : P → F)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P F, Q ≠ 0 ∧ ∀ x : P → F,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : F →+* MvPolynomial P F)*M
  have hEval (x : P → F) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : F →+* MvPolynomial P F)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]

theorem common_injective {K P : Type} [Fintype K] [Infinite F]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P F))
    (h : ∀ k,∃ x : P → F,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → F,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → F,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩


theorem injective_map {L I U : Type} [Field L] [Fintype I] [Fintype U]
    (f : F →+* L) (A : Matrix I U F)
    (h : Function.Injective A.mulVec) :
    Function.Injective (A.map f).mulVec := by
  classical
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  have hleft : B.map f * A.map f=1 := by
    rw [← Matrix.map_mul,hBA]
    ext i j
    by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]
  intro v w he
  have H := congrArg (B.map f).mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.one_mulVec] at H
  exact H

/-- Any nonnegative entry exponent is allowed, including a degree-one
overlapping mask or a high-degree ordered torus degeneration. -/
noncomputable def weighted {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) : Matrix I U (MvPolynomial Unit F) :=
  fun i j => C (A i j) * X () ^ e i j

theorem weighted_eval {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) (t : F) :
    (weighted A e).map (eval (fun _ : Unit => t)) =
      (Matrix.of (fun i j => A i j * t ^ e i j)) := by
  ext i j
  simp [weighted,Matrix.map_apply]

theorem nonzero_parameter {I U : Type} [Fintype I] [Fintype U] [Infinite F]
    (A : Matrix I U F) (e : I → U → ℕ)
    (h : Function.Injective
      (Matrix.of (fun i j => A i j * (0:F)^e i j)).mulVec) :
    ∃ t : F, t≠0 ∧ Function.Injective
      (Matrix.of (fun i j => A i j * t^e i j)).mulVec := by
  have h0 : Function.Injective
      ((weighted A e).map (eval (fun _ : Unit => (0:F)))).mulVec := by
    rw [weighted_eval]
    exact h
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial (weighted A e) (fun _ => 0) h0
  have hn : Q*X () ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → F,eval v (Q*X ()) ≠ 0 := by
    by_contra! H
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  have hi := hgood v (mul_ne_zero_iff.mp hv).1
  rw [hc,weighted_eval] at hi
  exact hi

end Specialization

section Transfer

variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I]

noncomputable def liftParams (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I J (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun i j => rename Sum.inl (M i j)

noncomputable def rightParams :
    Matrix J I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun j i => X (.inr (j,i))

noncomputable def universalProduct (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  liftParams M * rightParams

noncomputable def universalDet (M : Matrix I J (MvPolynomial P ℤ)) :
    MvPolynomial (P ⊕ (J × I)) ℤ :=
  Matrix.det (universalProduct M)

/-- Evaluate the determinant with the extra variables interpreted as
the entries of a candidate right inverse. -/
theorem eval_universalDet {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (v : P ⊕ (J × I) → K) :
    eval₂Hom (Int.castRingHom K) v (universalDet M) =
      (M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) *
        (Matrix.of (fun j i => v (.inr (j,i))))).det := by
  classical
  let E := eval₂Hom (Int.castRingHom K) v
  have hL : (liftParams M).map E =
      M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) := by
    ext i j
    change eval₂Hom (Int.castRingHom K) v (rename Sum.inl (M i j)) =
      eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl) (M i j)
    rw [eval₂Hom_rename]
  have hR : (rightParams (I:=I) (J:=J) (P:=P)).map E =
      (Matrix.of (fun j i => v (.inr (j,i)))) := by
    ext j i
    simp [rightParams,E,Matrix.map_apply]
  change E (Matrix.det (universalProduct M))=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have hprod : (universalProduct M).map E = (liftParams M).map E *
      (rightParams (I:=I) (J:=J) (P:=P)).map E := by
    unfold universalProduct
    exact Matrix.map_mul
  rw [hprod,hL,hR]

/-- A surjective specialization of an integer-polynomial matrix over
ANY field, including an infinite extension of ZMod 1009, yields a
surjective complex specialization. No field embedding from positive
characteristic into C is asserted or required. -/
theorem transfer_surjective {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (x : P → K)
    (h : Function.Surjective (M.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ z : P → ℂ,
      Function.Surjective (M.map (eval₂Hom (Int.castRingHom ℂ) z)).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let v : P ⊕ (J × I) → K := Sum.elim x (fun q => B q.1 q.2)
  have hvL : v ∘ Sum.inl=x := rfl
  have hvR : (Matrix.of (fun j i => v (.inr (j,i))))=B := rfl
  have hvalue : eval₂Hom (Int.castRingHom K) v (universalDet M)=1 := by
    rw [eval_universalDet,hvL,hvR,hB,Matrix.det_one]
  have hZ : universalDet M≠0 := by
    intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  let D : MvPolynomial (P ⊕ (J × I)) ℂ :=
    MvPolynomial.map (Int.castRingHom ℂ) (universalDet M)
  have hD : D≠0 := by
    intro hz
    apply hZ
    apply MvPolynomial.map_injective (Int.castRingHom ℂ)
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    rw [map_zero]
    exact hz
  have hex : ∃ w : P ⊕ (J × I) → ℂ, eval w D≠0 := by
    by_contra! hh
    apply hD
    apply MvPolynomial.funext
    intro w
    rw [hh w,map_zero]
  obtain ⟨w,hw⟩ := hex
  have hE : eval₂Hom (Int.castRingHom ℂ) w (universalDet M)≠0 := by
    change eval₂ (Int.castRingHom ℂ) w (universalDet M)≠0
    rw [eval₂_eq_eval_map]
    exact hw
  rw [eval_universalDet] at hE
  let A := M.map (eval₂Hom (Int.castRingHom ℂ) (w ∘ Sum.inl))
  let B' : Matrix J I ℂ := fun j i => w (.inr (j,i))
  have hs : Function.Surjective (A*B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hE))
  refine ⟨w ∘ Sum.inl,?_⟩
  intro y
  obtain ⟨u,hu⟩ := hs y
  exact ⟨B'.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end Transfer

section Tangent
abbrev Cells (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Params (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Literal universal three-arm tangent. All coefficients lie in Z. -/
noncomputable def tangentZ (a b c r : ℕ) :
    Matrix (Cells a b c) (Params a b c r) (MvPolynomial (Params a b c r) ℤ) :=
  fun (i,j,k) (t,s) => match s with
    | .inl v => if v=i then X (t,.inr (.inl j))*X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i)*X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i)*X (t,.inr (.inl j)) else 0

theorem tangent_action {K : Type} [Field K] {a b c r : ℕ}
    (p q : Params a b c r → K) (i : Fin a) (j : Fin b) (k : Fin c) :
    ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) p)).mulVec q (i,j,k) =
      ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
  change (∑ s : Params a b c r,
    eval₂Hom (Int.castRingHom K) p (tangentZ a b c r (i,j,k) s)*q s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangentZ,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

/-- Transfer directly to the exact original bounded integer grid.
The auxiliary inverse variables do not enlarge that grid. -/
theorem bounded_of_field_witness {K : Type} [Field K] {a b c r : ℕ}
    (x : Params a b c r → K)
    (h : Function.Surjective
      ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1),
    ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
    ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1),
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  obtain ⟨p,hp⟩ := transfer_surjective (tangentZ a b c r) x h
  apply BoundedGrid.bounded_of_witness
  refine ⟨fun t i => p (t,.inl i),fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)),?_⟩
  intro T
  obtain ⟨q,hq⟩ := hp (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangent_action p q i j k)

end Tangent


end ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionLiteralParameterGlue
section





/-! Literal common-core polynomial parameter family.
The same actual supported factors occur in the core, local and cross
matrices. The original coordinate restrictions are copied verbatim
from HeadCoreFactorPort (apart from coefficient polymorphism).
No packed finite certificate library is imported.
-/
namespace ResearchVerification.Friedland.SquareH2.LiteralParameterGlue

open Matrix GroupedCollisionGlue MvPolynomial
open scoped BigOperators

abbrev Axis (q h : ℕ) := (Fin q × Fin 2) ⊕ Fin h
abbrev Point (q a k : ℕ) := (Fin q × Fin a) ⊕ Fin k
abbrev Row (a q h : ℕ) := Fin a × Axis q h × Axis q h
abbrev Col (a q h k : ℕ) := Point q a k × (Fin a ⊕ (Axis q h ⊕ Axis q h))
abbrev LA (h : ℕ) := Fin 2 ⊕ Fin h
abbrev CR (a h : ℕ) := Fin a × Fin h × Fin h
abbrev BR (a h : ℕ) := Fin a × ((Fin 2 × LA h) ⊕ (Fin h × Fin 2))
abbrev LR (a h : ℕ) := Fin a × LA h × LA h
abbrev XR (a : ℕ) := Fin a × Fin 2 × Fin 2
abbrev CE (a h k : ℕ) := Fin k × (Fin a ⊕ (Fin h ⊕ Fin h))
abbrev LE (a h k : ℕ) :=
  (Fin a × (Fin a ⊕ (LA h ⊕ LA h))) ⊕ (Fin k × (Fin 2 ⊕ Fin 2))
abbrev XE (a : ℕ) := Fin a × (Fin 2 ⊕ Fin 2)

def nc (a h : ℕ) := a*(h*h)
def nb (a h : ℕ) := a*(2*(2+h)+h*2)
def nl (a h k : ℕ) := a*(a+((2+h)+(2+h)))+k*(2+2)
def ns (a h k : ℕ) := k*(a+(h+h))
def nx (a : ℕ) := a*(2*2)

variable {a q h k : ℕ}

def crCode : CR a h ≃ Fin (nc a h) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def laCode : LA h ≃ Fin (2+h) := finSumFinEquiv

def brCode : BR a h ≃ Fin (nb a h) :=
  ((Equiv.refl (Fin a)).prodCongr
    (((((Equiv.refl (Fin 2)).prodCongr laCode).trans finProdFinEquiv).sumCongr
      (finProdFinEquiv : Fin h × Fin 2 ≃ Fin (h*2))).trans finSumFinEquiv)).trans
    finProdFinEquiv

def xrCode : XR a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def ceCode : CE a h k ≃ Fin (ns a h k) :=
  ((Equiv.refl (Fin k)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finProdFinEquiv

def leCode : LE a h k ≃ Fin (nl a h k) :=
  (((((Equiv.refl (Fin a)).prodCongr
    (((Equiv.refl (Fin a)).sumCongr ((laCode.sumCongr laCode).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finProdFinEquiv).sumCongr
    (((Equiv.refl (Fin k)).prodCongr finSumFinEquiv).trans finProdFinEquiv))).trans finSumFinEquiv

def xeCode : XE a ≃ Fin (nx a) :=
  ((Equiv.refl (Fin a)).prodCongr finSumFinEquiv).trans finProdFinEquiv

def localPartition : BR a h ⊕ CR a h ≃ LR a h where
  toFun := fun p => match p with
    | .inl (i,.inl (j,l)) => (i,.inl j,l)
    | .inl (i,.inr (j,l)) => (i,.inr j,.inl l)
    | .inr (i,j,l) => (i,.inr j,.inr l)
  invFun := fun p => match p with
    | (i,.inl j,l) => .inl (i,.inl (j,l))
    | (i,.inr j,.inl l) => .inl (i,.inr (j,l))
    | (i,.inr j,.inr l) => .inr (i,j,l)
  left_inv := by rintro (⟨i,⟨j,l⟩|⟨j,l⟩⟩|⟨i,j,l⟩) <;> rfl
  right_inv := by rintro ⟨i,j,l⟩; rcases j with j|j <;> rcases l with l|l <;> rfl

def localCode : Fin (nb a h+nc a h) ≃ LR a h :=
  (finSumFinEquiv.symm.trans (brCode.symm.sumCongr crCode.symm)).trans localPartition

def axisAt (b : Fin q) : LA h → Axis q h
  | .inl j => .inl (b,j)
  | .inr j => .inr j

theorem axisAt_injective (b : Fin q) : Function.Injective (axisAt (h:=h) b) := by
  intro u v H
  rcases u with u|u <;> rcases v with v|v <;> simp_all [axisAt]

def axisBlock : Axis q h → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none

def pointOwner : Point q a k → Option (Fin q)
  | .inl p => some p.1
  | .inr _ => none

def coreAt (j : Fin (nc a h)) : Row a q h :=
  let (i,u,v) := crCode.symm j
  (i,.inr u,.inr v)

def borderAt (b : Fin q) (j : Fin (nb a h)) : Row a q h :=
  let (i,u,v) := localPartition (.inl (brCode.symm j))
  (i,axisAt b u,axisAt b v)

def localAt (b : Fin q) (j : Fin (nb a h+nc a h)) : Row a q h :=
  let (i,u,v) := localCode j
  (i,axisAt b u,axisAt b v)

def crossAt (b c : Fin q) (j : Fin (nx a)) : Row a q h :=
  let (i,u,v) := xrCode.symm j
  (i,.inl (b,u),.inl (c,v))

theorem coreAt_inj : Function.Injective (coreAt (a:=a) (q:=q) (h:=h)) := by
  intro i j H
  apply crCode.symm.injective
  rcases hi : crCode.symm i with ⟨x,u,v⟩
  rcases hj : crCode.symm j with ⟨y,w,z⟩
  simp_all [coreAt,Prod.mk.injEq]

theorem localAt_inj (b : Fin q) : Function.Injective (localAt (a:=a) (h:=h) b) := by
  intro i j H
  apply localCode.injective
  rcases hi : localCode i with ⟨x,u,v⟩
  rcases hj : localCode j with ⟨y,w,z⟩
  simpa [localAt,hi,hj,Prod.mk.injEq,(axisAt_injective b).eq_iff] using H

theorem crossAt_inj (b c : Fin q) : Function.Injective (crossAt (a:=a) (h:=h) b c) := by
  intro i j H
  apply xrCode.symm.injective
  rcases hi : xrCode.symm i with ⟨x,u,v⟩
  rcases hj : xrCode.symm j with ⟨y,w,z⟩
  simpa [crossAt,hi,hj,Prod.mk.injEq] using H

theorem localAt_border (b : Fin q) (j : Fin (nb a h)) :
    localAt b (finSumFinEquiv (.inl j))=borderAt b j := by
  simp [localAt,localCode,borderAt]

theorem localAt_core (b : Fin q) (j : Fin (nc a h)) :
    localAt b (finSumFinEquiv (.inr j))=coreAt j := by
  simp [localAt,localCode,localPartition,coreAt,axisAt]

open HeadCoreSupport (inside covered crossRegion)

theorem axis_preimage (b : Fin q) (j : Axis q h)
    (H : inside axisBlock (some b) j) : ∃ u,axisAt b u=j := by
  rcases j with ⟨v,w⟩|v
  · have hv : v=b := by simpa [inside,axisBlock] using H
    subst v
    exact ⟨.inl w,rfl⟩
  · exact ⟨.inr v,rfl⟩

theorem core_range (j : Row a q h) (H : inside axisBlock none j.2.1 ∧
    inside axisBlock none j.2.2) : j ∈ Set.range coreAt := by
  rcases j with ⟨i,j,l⟩
  rcases j with j|j <;> rcases l with l|l
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · simp [inside,axisBlock] at H
  · exact ⟨crCode (i,j,l),by simp [coreAt]⟩

theorem local_range (b : Fin q) (j : Row a q h)
    (H : inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :
    j ∈ Set.range (localAt b) := by
  obtain ⟨u,hu⟩ := axis_preimage b j.2.1 H.1
  obtain ⟨v,hv⟩ := axis_preimage b j.2.2 H.2
  exact ⟨localCode.symm (j.1,u,v),by simp [localAt,hu,hv]⟩

theorem cross_range (b c : Fin q) (j : Row a q h)
    (H : crossRegion axisBlock b c j.2.1 j.2.2) : j ∈ Set.range (crossAt b c) := by
  rcases j with ⟨i,j,l⟩
  rcases j with ⟨j,u⟩|j <;> rcases l with ⟨l,v⟩|l
  · have hh : j=b ∧ l=c := by simpa [crossRegion,axisBlock] using H
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨xrCode (i,u,v),by simp [crossAt]⟩
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H
  · simp [crossRegion,axisBlock] at H

theorem local_inside (b : Fin q) (i : Fin (nb a h+nc a h)) :
    inside axisBlock (some b) (localAt b i).2.1 ∧
      inside axisBlock (some b) (localAt b i).2.2 := by
  rcases H : localCode i with ⟨x,j,l⟩
  rcases j with j|j <;> rcases l with l|l <;> simp [localAt,H,axisAt,inside,axisBlock]

theorem core_inside (i : Fin (nc a h)) : inside axisBlock none (coreAt (q:=q) i).2.1 ∧
    inside axisBlock none (coreAt (q:=q) i).2.2 := by
  rcases H : crCode.symm i with ⟨x,j,l⟩
  simp [coreAt,H,inside,axisBlock]



structure Data (R : Type) (a q h k : ℕ) where
  x : Point q a k → Fin a → R
  y : Point q a k → LA h → R
  z : Point q a k → LA h → R

section Ring
variable {R : Type} [CommRing R]

def X (D : Data R a q h k) : Point q a k → Fin a → R := D.x

def Y (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.y (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.y (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.y (.inr t) (.inr j)

def Z (D : Data R a q h k) : Point q a k → Axis q h → R
  | .inl (b,t),.inl (c,j) => if b=c then D.z (.inl (b,t)) (.inl j) else 0
  | .inl (b,t),.inr j => D.z (.inl (b,t)) (.inr j)
  | .inr _,.inl _ => 0
  | .inr t,.inr j => D.z (.inr t) (.inr j)

def entry (D : Data R a q h k) (j : Row a q h) (c : Col a q h k) : R :=
  match c with
  | (t,.inl i) => if i=j.1 then Y D t j.2.1*Z D t j.2.2 else 0
  | (t,.inr (.inl u)) => if u=j.2.1 then X D t j.1*Z D t j.2.2 else 0
  | (t,.inr (.inr v)) => if v=j.2.2 then X D t j.1*Y D t j.2.1 else 0

def coreEq (u : CE a h k) : Col a q h k :=
  (Sum.inr u.1,match u.2 with
    | .inl i => .inl i
    | .inr (.inl j) => .inr (.inl (.inr j))
    | .inr (.inr j) => .inr (.inr (.inr j)))

def localEq (b : Fin q) : LE a h k → Col a q h k
  | .inl (t,.inl i) => (.inl (b,t),.inl i)
  | .inl (t,.inr (.inl j)) => (.inl (b,t),.inr (.inl (axisAt b j)))
  | .inl (t,.inr (.inr j)) => (.inl (b,t),.inr (.inr (axisAt b j)))
  | .inr (t,.inl j) => (.inr t,.inr (.inl (.inl (b,j))))
  | .inr (t,.inr j) => (.inr t,.inr (.inr (.inl (b,j))))

def crossEq (b c : Fin q) : XE a → Col a q h k
  | (t,.inl j) => (.inl (b,t),.inr (.inr (.inl (c,j))))
  | (t,.inr j) => (.inl (c,t),.inr (.inl (.inl (b,j))))

def coreMatrix (D : Data R a q h k) : Matrix (Fin (ns a h k)) (Fin (nc a h)) R :=
  fun u j => entry (q:=q) D (coreAt j) (coreEq (ceCode.symm u))

def localMatrix (D : Data R a q h k) (b : Fin q) :
    Matrix (Fin (nl a h k)) (Fin (nb a h+nc a h)) R :=
  fun u j => entry D (localAt b j) (localEq b (leCode.symm u))

def crossMatrix (D : Data R a q h k) (b c : Fin q) : Matrix (Fin (nx a)) (Fin (nx a)) R :=
  fun u j => entry (h:=h) (k:=k) D (crossAt b c j) (crossEq b c (xeCode.symm u))



def jointMatrix (D : Data R a q h k) :=
  HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)

def mapData {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : Data S a q h k :=
  ⟨fun t i => f (D.x t i),fun t i => f (D.y t i),fun t i => f (D.z t i)⟩

theorem mapY {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Y (mapData f D) t j=f (Y D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Y,mapData,H]
  · rfl
  · simp [Y]
  · rfl

theorem mapZ {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (t : Point q a k) (j : Axis q h) :
    Z (mapData f D) t j=f (Z D t j) := by
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j
  · by_cases H : b=c <;> simp [Z,mapData,H]
  · rfl
  · simp [Z]
  · rfl

theorem mapEntry {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (j : Row a q h) (u : Col a q h k) :
    entry (mapData f D) j u=f (entry D j u) := by
  rcases u with ⟨t,i|i|i⟩
  · by_cases H : i=j.1
    · simp only [entry,if_pos H,map_mul,mapY,mapZ]
    · simp [entry,H]
  · by_cases H : i=j.2.1
    · rw [show entry (mapData f D) j (t,.inr (.inl i)) =
          X (mapData f D) t j.1 * Z (mapData f D) t j.2.2 by simp only [entry,if_pos H],
        mapZ]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]
  · by_cases H : i=j.2.2
    · rw [show entry (mapData f D) j (t,.inr (.inr i)) =
          X (mapData f D) t j.1 * Y (mapData f D) t j.2.1 by simp only [entry,if_pos H],
        mapY]
      simp only [entry,if_pos H,map_mul,X,mapData]
    · simp [entry,H]

theorem mapCore {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (coreMatrix D).map f=coreMatrix (mapData f D) := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapLocal {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b : Fin q) :
    (localMatrix D b).map f=localMatrix (mapData f D) b := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapCross {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) (b c : Fin q) :
    (crossMatrix D b c).map f=crossMatrix (mapData f D) b c := by
  ext i j
  exact (mapEntry f D _ _).symm

theorem mapJoint {S : Type} [CommRing S] (f : R →+* S)
    (D : Data R a q h k) : (jointMatrix D).map f=jointMatrix (mapData f D) := by
  unfold jointMatrix
  rw [HeadCoreJointLift.joint_map,mapCore]
  congr 1
  funext b
  exact mapLocal f D b

end Ring

section Field
variable {K : Type} [Field K]

theorem supportedY (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Y (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Y,Y,eq_comm]

theorem supportedZ (D : Data K a q h k) : HeadCoreSupport.Supported axisBlock pointOwner (Z (a:=a) (q:=q) (h:=h) (k:=k) D) := by
  intro t j H
  rcases t with ⟨b,t⟩|t <;> rcases j with ⟨c,j⟩|j <;>
    simp_all [HeadCoreSupport.inside,axisBlock,pointOwner,Z,Z,eq_comm]

theorem col_zero (D : Data K a q h k) (f : Row a q h → K) (t : Point q a k)
    (arm : Fin a ⊕ (Axis q h ⊕ Axis q h))
    (H : (∀ u,eval3 f u (Y D t) (Z D t)=0) ∧
      (∀ v,eval3 f (X (h:=h) D t) v (Z D t)=0) ∧
      (∀ w,eval3 f (X (h:=h) D t) (Y D t) w=0)) :
    ∑ j : Row a q h,(entry D j (t,arm):K)*f j=0 := by
  classical
  rcases arm with i|u|v
  · have hh := H.1 (fun j => if i=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*(if i=j.1 then 1 else 0)*Y D t j.2.1*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : i=j.1 <;> simp [entry,he,Y,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.1 (fun j => if u=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*(if u=j.2.1 then 1 else 0)*Z D t j.2.2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : u=j.2.1 <;> simp [entry,he,X,Z]
        all_goals ring
      _ = 0 := hh
  · have hh := H.2.2 (fun j => if v=j then 1 else 0)
    unfold eval3 at hh
    calc
      _ = ∑ j : Row a q h,f j*X (h:=h) D t j.1*Y D t j.2.1*(if v=j.2.2 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : v=j.2.2 <;> simp [entry,he,X,Y]
        all_goals ring
      _ = 0 := hh

theorem restrict_column {U : Type} [Fintype U] (D : Data K a q h k) (e : U → Row a q h)
    (he : Function.Injective e) (c : Col a q h k) (f : Row a q h → K)
    (H : ∑ j,(entry D j c:K)*f j=0)
    (hs : ∀ j,j ∉ Set.range e → f j=0) : ∑ i,(entry D (e i) c:K)*f (e i)=0 := by
  classical
  let M : Matrix (Col a q h k) (Row a q h) K := fun c j => entry D j c
  exact HeadCoreFiniteKernel.restricted_row_zero M e he c f H
    (fun j hj => by rw [hs j hj,mul_zero])

open HeadCoreSupport (LocalTest CrossTest)

theorem local_from_tests (D : Data K a q h k) (f : Row a q h → K)
    (H : ∀ b : Option (Fin q),LocalTest axisBlock pointOwner
      (X (h:=h) (k:=k) D) (Y D) (Z D) b
      (HeadCoreSupport.cut (fun j l => inside axisBlock b j ∧ inside axisBlock b l) f)) :
    (coreMatrix (a:=a) (q:=q) (h:=h) (k:=k) D).mulVec
      (fun j => f (coreAt j))=0 ∧
    ∀ b : Fin q,(localMatrix (a:=a) (h:=h) (k:=k) D b).mulVec
      (HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)))=0 := by
  classical
  constructor
  · funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock none j ∧ inside axisBlock none l) f
    let c := coreEq (q:=q) (ceCode.symm u)
    have ht : pointOwner c.1=none := rfl
    have H0 := col_zero D g c.1 c.2 (H none c.1 (Or.inl ht))
    have Hr := restrict_column D coreAt coreAt_inj c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock none j.2.1 ∧ inside axisBlock none j.2.2) :=
        fun e => hj (core_range j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nc a h)) : g (coreAt j)=f (coreAt j) := by
      simp [g,HeadCoreSupport.cut,core_inside j]
    change (∑ j : Fin (nc a h), (entry D (coreAt j) c : K)*f (coreAt j))=0
    simpa only [he] using Hr
  · intro b
    funext u
    let g := HeadCoreSupport.cut (fun j l => inside axisBlock (some b) j ∧ inside axisBlock (some b) l) f
    let c := localEq b (leCode.symm u)
    have ht : pointOwner c.1=some b ∨ pointOwner c.1=none := by
      rcases hu : leCode.symm u with ⟨t,i|j|l⟩|⟨t,j|l⟩ <;>
        simp [c,hu,localEq,pointOwner]
    have H0 := col_zero D g c.1 c.2 (H (some b) c.1 ht)
    have Hr := restrict_column D (localAt b) (localAt_inj b) c g H0 (by
      intro j hj
      have hn : ¬(inside axisBlock (some b) j.2.1 ∧ inside axisBlock (some b) j.2.2) :=
        fun e => hj (local_range b j e)
      simp [g,HeadCoreSupport.cut,hn])
    have he (j : Fin (nb a h+nc a h)) : g (localAt b j)=
        HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j := by
      have Hinside := local_inside b j
      have hg : g (localAt b j)=f (localAt b j) := by simp [g,HeadCoreSupport.cut,Hinside]
      rw [hg]
      obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin (nb a h) ⊕ Fin (nc a h) ≃ Fin (nb a h+nc a h)).surjective j
      rcases u with u|u
      · rw [localAt_border]
        simp [HeadCoreJointLift.localVec]
      · rw [localAt_core]
        simp [HeadCoreJointLift.localVec]
    change (∑ j : Fin (nb a h+nc a h), (entry D (localAt b j) c : K)*
      HeadCoreJointLift.localVec (fun j => f (coreAt j)) (fun j => f (borderAt b j)) j)=0
    simpa only [he] using Hr

theorem cross_from_test (D : Data K a q h k) (b c : Fin q) (f : Row a q h → K)
    (H : CrossTest pointOwner (X (h:=h) (k:=k) D) (Y D) (Z D) b c f)
    (hs : ∀ j,¬ crossRegion axisBlock b c j.2.1 j.2.2 → f j=0) :
    (crossMatrix (a:=a) (h:=h) (k:=k) D b c).mulVec
      (fun j => f (crossAt b c j))=0 := by
  classical
  funext u
  let d : Col a q h k := crossEq b c (xeCode.symm u)
  have h0 : ∑ j : Row a q h,(entry D j d:K)*f j=0 := by
    rcases hu : xeCode.symm u with ⟨t,j|j⟩
    · have hh := H.2 (.inl (b,t)) rfl (fun l => if (.inl (c,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (b,t)) p.1*Y D (.inl (b,t)) p.2.1*
            (if (.inl (c,j):Axis q h)=p.2.2 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (c,j):Axis q h)=p.2.2 <;>
            simp [d,hu,crossEq,entry,e,X,Y]
          all_goals ring
        _ = 0 := hh
    · have hh := H.1 (.inl (c,t)) rfl (fun l => if (.inl (b,j):Axis q h)=l then 1 else 0)
      unfold eval3 at hh
      calc
        _ = ∑ p : Row a q h,f p*X (h:=h) D (.inl (c,t)) p.1*
            (if (.inl (b,j):Axis q h)=p.2.1 then 1 else 0)*Z D (.inl (c,t)) p.2.2 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases e : (.inl (b,j):Axis q h)=p.2.1 <;>
            simp [d,hu,crossEq,entry,e,X,Z]
          all_goals ring
        _ = 0 := hh
  have Hr := restrict_column D (crossAt b c) (crossAt_inj b c) d f h0
    (fun j hj => hs j (fun e => hj (cross_range b c j e)))
  change (∑ j : Fin (nx a), (entry D (crossAt b c j) d : K)*f (crossAt b c j))=0
  exact Hr



theorem joint_zero (D : Data K a q h k)
    (H : Function.Injective (jointMatrix D).mulVec)
    (v : Fin (nc a h) → K) (z : Fin q → Fin (nb a h) → K)
    (hc : (coreMatrix D).mulVec v=0)
    (hl : ∀ b,(localMatrix D b).mulVec (HeadCoreJointLift.localVec v (z b))=0) :
    v=0 ∧ ∀ b,z b=0 := by
  let f : Fin (nc a h) ⊕ (Fin q × Fin (nb a h)) → K :=
    Sum.elim v (fun p => z p.1 p.2)
  have hf : (jointMatrix D).mulVec f=0 := by
    funext i
    rcases i with i|⟨b,u⟩
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inl i)=0
      rw [HeadCoreJointLift.core_apply]
      exact congrFun hc i
    · change (HeadCoreJointLift.joint (coreMatrix D) (localMatrix D)).mulVec f (.inr (b,u))=0
      rw [HeadCoreJointLift.local_apply]
      exact congrFun (hl b) u
  have hz : f=0 := H (hf.trans (Matrix.mulVec_zero _).symm)
  exact ⟨by funext j; exact congrFun hz (.inl j),
    fun b => by funext j; exact congrFun hz (.inr (b,j))⟩

end Field

section Complex

theorem spans (D : Data ℂ a q h k)
    (Hloc : Function.Injective (jointMatrix D).mulVec)
    (Hcross : ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix D b c).mulVec) :
    GenericSquareGrowth.Spans (Fin a) (Axis q h) (Point q a k) := by
  classical
  apply HeadCoreSupport.spans axisBlock pointOwner (X D) (Y D) (Z D)
    (supportedY D) (supportedZ D)
  · intro f H j hj
    obtain ⟨hc,hl⟩ := local_from_tests D f H
    obtain ⟨hv,hz⟩ := joint_zero D Hloc (fun j => f (coreAt j))
      (fun b j => f (borderAt b j)) hc hl
    rcases j with ⟨i,u,v⟩
    rcases u with ⟨b,u⟩|u <;> rcases v with ⟨c,v⟩|v
    · have he : b=c := by simpa [HeadCoreSupport.covered,axisBlock] using hj
      subst c
      have hh := congrFun (hz b) (brCode (i,.inl (u,.inl v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz b) (brCode (i,.inl (u,.inr v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun (hz c) (brCode (i,.inr (u,v)))
      simpa [borderAt,localPartition,axisAt] using hh
    · have hh := congrFun hv (crCode (i,u,v))
      simpa [coreAt] using hh
  · intro b c hbc f hsupport H
    have hz := cross_from_test D b c f H hsupport
    have h0 : (fun j => f (crossAt b c j))=0 :=
      Hcross b c hbc (hz.trans (Matrix.mulVec_zero _).symm)
    funext j
    by_cases hj : crossRegion axisBlock b c j.2.1 j.2.2
    · obtain ⟨i,rfl⟩ := cross_range b c j hj
      exact congrFun h0 i
    · exact hsupport j hj



abbrev Param (a q h k : ℕ) := Point q a k × (Fin a ⊕ (LA h ⊕ LA h))

def ofParams {R : Type} (v : Param a q h k → R) : Data R a q h k :=
  ⟨fun t i => v (t,.inl i),fun t j => v (t,.inr (.inl j)),
    fun t j => v (t,.inr (.inr j))⟩

def toParams {R : Type} (D : Data R a q h k) : Param a q h k → R
  | (t,.inl i) => D.x t i
  | (t,.inr (.inl j)) => D.y t j
  | (t,.inr (.inr j)) => D.z t j

theorem of_to {R : Type} (D : Data R a q h k) : ofParams (toParams D)=D := by
  cases D
  rfl

noncomputable def symbolic : Data (MvPolynomial (Param a q h k) ℂ) a q h k :=
  ofParams MvPolynomial.X

theorem eval_symbolic (v : Param a q h k → ℂ) :
    mapData (eval v) symbolic=ofParams v := by
  unfold symbolic ofParams mapData
  simp

/-- The exact cyclic witness on one pair of distinct heads, with
all other parameters arbitrary (here set to zero). -/
def crossData (b c : Fin q) (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) :
    Data ℂ a q h k where
  x := fun t i => match t with
    | .inl (g,t) =>
      if g=b then (if i=t then 1 else 0)
      else if g=c then (if i=t then 1 else 0)+(if i=σ t then 1 else 0) else 0
    | .inr _ => 0
  y := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=b then if j=0 then 1 else s t else 0
    | _,_ => 0
  z := fun t j => match t,j with
    | .inl (g,t),.inl j => if g=c then if j=0 then 1 else s t else 0
    | _,_ => 0

theorem cross_row (D : Data ℂ a q h k) (b c : Fin q) (v : Fin (nx a) → ℂ)
    (u : XE a) (hv : (crossMatrix D b c).mulVec v=0) :
    (∑ j : XR a,entry D (j.1,.inl (b,j.2.1),.inl (c,j.2.2)) (crossEq b c u)*
      v (xrCode j))=0 := by
  have H := congrFun hv (xeCode u)
  change (∑ j : Fin (nx a),entry D (crossAt b c j)
    (crossEq b c (xeCode.symm (xeCode u)))*v j)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← xrCode.sum_comp (fun j => entry D (crossAt b c j) (crossEq b c u)*v j)] at H
  simpa [crossAt] using H

theorem cross_witness (b c : Fin q) (hbc : b≠c)
    (σ : Fin a ≃ Fin a) (s : Fin a → ℂ) (hs : ∀ i,s i≠s (σ i)) :
    ∃ D : Data ℂ a q h k,Function.Injective (crossMatrix D b c).mulVec := by
  classical
  let D : Data ℂ a q h k := crossData b c σ s
  refine ⟨D,?_⟩
  have hz (v : Fin (nx a) → ℂ) (hv : (crossMatrix D b c).mulVec v=0) : v=0 := by
    let F : Fin a → Fin 2 → Fin 2 → ℂ := fun i j l => v (xrCode (i,j,l))
    have hY (i : Fin a) (j : Fin 2) : F i 0 j+s i*F i 1 j=0 := by
      have H := cross_row D b c v (i,.inl j) hv
      simp [D,crossData,entry,crossEq,X,Y,Fintype.sum_prod_type,
        Fin.sum_univ_two,ite_mul,mul_ite] at H
      rw [Finset.sum_add_distrib] at H
      simpa [F,Finset.sum_ite_eq,Finset.sum_ite_eq'] using H
    have hZ (i : Fin a) (j : Fin 2) : F i j 0+s i*F i j 1+
        (F (σ i) j 0+s i*F (σ i) j 1)=0 := by
      have H := cross_row D b c v (i,.inr j) hv
      have H' : (∑ x : Fin a, ((if x=i then (1:ℂ) else 0)+
          (if x=σ i then 1 else 0))*(F x j 0+s i*F x j 1))=0 := by
        simp [D,crossData,entry,crossEq,X,Z,Ne.symm hbc,
          Fintype.sum_prod_type,Fin.sum_univ_two,ite_mul,mul_ite] at H
        convert H using 1
        apply Finset.sum_congr rfl
        intro x _
        dsimp [F]
        ring
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true] at H'
      exact H'
    have hF := UniversalTwoHeadCross.cross_kernel_zero σ s hs F hY hZ
    funext j
    obtain ⟨⟨i,u,w⟩,rfl⟩ := xrCode.surjective j
    exact congrFun (congrFun (congrFun hF i) u) w
  intro v w he
  apply sub_eq_zero.mp
  apply hz
  rw [Matrix.mulVec_sub,he,sub_self]

/-- A covered witness and independent witnesses for the ordered
cross sectors can be specialized simultaneously. Neither the
covered witness nor the cross witnesses need agree beforehand. -/
theorem common (D : Data ℂ a q h k)
    (hl : Function.Injective (jointMatrix D).mulVec)
    (hc : ∀ b c : Fin q,b≠c → ∃ E : Data ℂ a q h k,
      Function.Injective (crossMatrix E b c).mulVec) :
    ∃ E : Data ℂ a q h k,Function.Injective (jointMatrix E).mulVec ∧
      ∀ b c : Fin q,b≠c → Function.Injective (crossMatrix E b c).mulVec := by
  classical
  let P := Param a q h k
  let J := jointMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k))
  have hJ : Function.Injective (J.map (eval (toParams D))).mulVec := by
    dsimp [J]
    rw [mapJoint,eval_symbolic,of_to]
    exact hl
  obtain ⟨A,hA,hAgood⟩ := FieldPolynomialTransfer.injectivity_polynomial J _ hJ
  let I := {p : Fin q × Fin q // p.1≠p.2}
  let M (p : I) := crossMatrix (symbolic (a:=a) (q:=q) (h:=h) (k:=k)) p.val.1 p.val.2
  have hw (p : I) : ∃ v : P → ℂ,Function.Injective ((M p).map (eval v)).mulVec := by
    obtain ⟨E,hE⟩ := hc p.val.1 p.val.2 p.property
    refine ⟨toParams E,?_⟩
    dsimp [M]
    rw [mapCross,eval_symbolic,of_to]
    exact hE
  choose v hv using hw
  choose Q hQ hgood using fun p => FieldPolynomialTransfer.injectivity_polynomial (M p) (v p) (hv p)
  have hp : (∏ p : I,Q p)≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => hQ p)
  have hprod : A*(∏ p : I,Q p)≠0 := mul_ne_zero hA hp
  have hex : ∃ w : P → ℂ,eval w (A*(∏ p : I,Q p))≠0 := by
    by_contra! H
    apply hprod
    apply MvPolynomial.funext
    intro w
    rw [H w,map_zero]
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,map_prod] at hw
  obtain ⟨hAw,hQw⟩ := mul_ne_zero_iff.mp hw
  refine ⟨ofParams w,?_,?_⟩
  · have H := hAgood w hAw
    dsimp [J] at H
    rw [mapJoint,eval_symbolic] at H
    exact H
  · intro b c hbc
    let p : I := ⟨(b,c),hbc⟩
    have H := hgood p w (Finset.prod_ne_zero_iff.mp hQw p (Finset.mem_univ p))
    dsimp [M,p] at H
    rw [mapCross,eval_symbolic] at H
    exact H

theorem bounded_of_local (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℂ a q h k) (hl : Function.Injective (jointMatrix D).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨n,rfl⟩ : ∃ n,a=n+2 := ⟨a-2,by omega⟩
  have hc (b c : Fin q) (hbc : b≠c) :
      ∃ E : Data ℂ (n+2) q h k,Function.Injective (crossMatrix E b c).mulVec := by
    apply cross_witness b c hbc (UniversalTwoHeadCross.cycle n) (fun i => (i.val:ℂ))
    intro i he
    apply UniversalTwoHeadCross.cycle_ne n i
    apply Fin.ext
    exact Nat.cast_injective he
  obtain ⟨E,hE,hcross⟩ := common D hl hc
  let eb : Axis q h ≃ Fin m := (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hm.symm))
  let er : Point q (n+2) k ≃ Fin (SquareWidthAnchors.expected (n+2) m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hr.symm))
  exact GenericSquareGrowth.bounded_of_spans _ m
    (GenericSquareGrowth.reindex (Equiv.refl _) eb.symm er.symm (spans E hE hcross))

/-- Only a modular covered kernel is required. No numerical
cross matrices, no common actual finite-field specialization. -/
theorem bounded_of_modular (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k)
    (hl : ∀ v, (jointMatrix (mapData (Int.castRingHom (ZMod 1009)) D)).mulVec v=0 → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_local a m q h k ha hm hr (mapData (Int.castRingHom ℂ) D)
  intro v w he
  have H : (jointMatrix (mapData (Int.castRingHom ℂ) D)).mulVec (v-w)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  rw [← mapJoint] at H
  apply sub_eq_zero.mp
  apply HeadCoreJointLift.complex_kernel (jointMatrix D) _ _ H
  intro x hx
  change ((jointMatrix D).map (Int.castRingHom (ZMod 1009))).mulVec x=0 at hx
  rw [mapJoint] at hx
  exact hl x hx

end Complex

end ResearchVerification.Friedland.SquareH2.LiteralParameterGlue

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionLiteralAdaptedEquations
section


/-! Derive the actual pure and mixed equations used by adapted-factor-border
from the literal local matrix. No rank claim about an independently
constructed matrix is assumed. Only necessary equations are used.
-/
namespace ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations

open Matrix LiteralParameterGlue
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ}

abbrev Form (K : Type) (a h : ℕ) := Fin a → LA h → LA h → K

def formOf (v : Fin (nb a h+nc a h) → K) : Form K a h :=
  fun i j l => v (localCode.symm (i,j,l))

def pairEval {J L : Type} [Fintype J] [Fintype L]
    (F : J → L → K) (y : J → K) (z : L → K) : K :=
  ∑ j : J,y j*(∑ l : L,F j l*z l)

def pureY (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.y (.inl (b,p))

def pureZ (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.z (.inl (b,p))

def markY (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.y (.inr t) (.inr j)

def markZ (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.z (.inr t) (.inr j)

theorem y_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Y D (.inl (b,p)) (axisAt b j)=pureY D b p j := by
  cases j <;> simp [Y,axisAt,pureY]

theorem z_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Z D (.inl (b,p)) (axisAt b j)=pureZ D b p j := by
  cases j <;> simp [Z,axisAt,pureZ]

theorem y_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Y D (.inr t) (axisAt b j)=markY D t j := by
  cases j <;> rfl

theorem z_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Z D (.inr t) (axisAt b j)=markZ D t j := by
  cases j <;> rfl

theorem row_zero (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (l : LE a h k) :
    (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
      entry D (i,axisAt b j,axisAt b u) (localEq b l)*formOf v i j u)=0 := by
  have H := congrFun hv (leCode l)
  change (∑ i : Fin (nb a h+nc a h),
    entry D (localAt b i) (localEq b (leCode.symm (leCode l)))*v i)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← localCode.symm.sum_comp (fun i =>
    entry D (localAt b i) (localEq b l)*v i)] at H
  simpa only [localAt,Equiv.apply_symm_apply,formOf,Fintype.sum_prod_type] using H

def firstMatrix (D : Data K a q h k) (b : Fin q) : Matrix (Fin a) (Fin a) K :=
  fun p i => D.x (.inl (b,p)) i

def transformed (D : Data K a q h k) (b : Fin q) (G : Form K a h) :
    Form K a h :=
  fun p j l => ∑ i : Fin a,firstMatrix D b p i*G i j l

theorem radial_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p i : Fin a) :
    pairEval (formOf v i) (pureY D b p) (pureZ D b p)=0 := by
  have H := row_zero D b v hv (.inl (p,.inl i))
  simp only [localEq,entry,y_pure,z_pure,ite_mul,zero_mul,
    Finset.sum_ite_irrel] at H
  -- The remaining equality is a scalar product in a different order.
  have H' : (∑ j : LA h,∑ l : LA h,
      pureY D b p j*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold pairEval
  simp only [Finset.mul_sum]
  calc
    _ = ∑ j : LA h,∑ l : LA h,
        pureY D b p j*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'

/-- A literal long-arm row; no quotient coordinates have been introduced yet. -/
theorem y_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (j : LA h) :
    (∑ l : LA h,transformed D b (formOf v) p j l*pureZ D b p l)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inl j)))
  simp only [localEq,entry,z_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul,Finset.sum_ite_irrel] at H
  have H' : (∑ i : Fin a,∑ l : LA h,
      D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ l : LA h,
        D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'

theorem z_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (l : LA h) :
    (∑ j : LA h,transformed D b (formOf v) p j l*pureY D b p j)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inr l)))
  simp only [localEq,entry,y_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul] at H
  have H' : (∑ i : Fin a,∑ j : LA h,
      D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ j : LA h,
        D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := H'

theorem radial_transformed (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p t : Fin a) :
    pairEval (transformed D b (formOf v) p) (pureY D b t) (pureZ D b t)=0 := by
  calc
    _ = ∑ i : Fin a,firstMatrix D b p i*
        pairEval (formOf v i) (pureY D b t) (pureZ D b t) := by
      simp only [pairEval,transformed,Finset.sum_mul,Finset.mul_sum]
      calc
        _ = ∑ j : LA h,∑ i : Fin a,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = ∑ i : Fin a,∑ j : LA h,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro l _
          ring
    _ = 0 := by simp [radial_original D b v hv]

/-- Fixed marks have coordinate first factors in every retained profile. -/
def CoordinateMarks (D : Data K a q h k) (e : Fin k → Fin a) : Prop :=
  ∀ t i,D.x (.inr t) i=if i=e t then 1 else 0

theorem mixed_y_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (j : Fin 2) :
    (∑ l : LA h,formOf v (e t) (.inl j) l*markZ D t l)=0 := by
  have H := row_zero D b v hv (.inr (t,.inl j))
  change (∑ i : Fin a,∑ u : LA h,∑ l : LA h,
    (if axisAt b (.inl j)=axisAt b u then
      D.x (.inr t) i*Z D (.inr t) (axisAt b l) else 0)*formOf v i u l)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,z_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ l : LA h,markZ D t l*formOf v (e t) (.inl j) l)=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'

theorem mixed_z_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (l : Fin 2) :
    (∑ j : LA h,formOf v (e t) j (.inl l)*markY D t j)=0 := by
  have H := row_zero D b v hv (.inr (t,.inr l))
  change (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
    (if axisAt b (.inl l)=axisAt b u then
      D.x (.inr t) i*Y D (.inr t) (axisAt b j) else 0)*formOf v i j u)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,y_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ j : LA h,markY D t j*formOf v (e t) j (.inl l))=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'

/-- The retained checked inverse is a left inverse of the actual
first-factor matrix. The original form is recovered slice by slice. -/
theorem restore (D : Data K a q h k) (b : Fin q) (G : Form K a h)
    (U : Matrix (Fin a) (Fin a) K) (hU : U*firstMatrix D b=1)
    (i : Fin a) (j l : LA h) :
    G i j l=∑ p : Fin a,U i p*transformed D b G p j l := by
  let g : Fin a → K := fun t => G t j l
  have H : U.mulVec ((firstMatrix D b).mulVec g)=g := by
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  exact (congrFun H i).symm

omit [Field K] in
/-- The actual shared core is unchanged by the coordinate partition. -/
theorem form_core (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (i : Fin a) (j l : Fin h) :
    formOf (HeadCoreJointLift.localVec v z) i (.inr j) (.inr l)=
      v (crCode (i,j,l)) := by
  have H : localCode (finSumFinEquiv (.inr (crCode (i,j,l))))=
      (i,.inr j,.inr l) := by
    simp [localCode,localPartition]
  unfold formOf
  rw [← H,Equiv.symm_apply_apply]
  simp [HeadCoreJointLift.localVec]


end ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedHead
section


/-! Both own long arms of a pure factor are removed in the original head
matrix. Unit ⊕ Fin h is the surviving private coordinate followed by the
unchanged core. This is the projection in adapted-factor-border/verify.py. -/
namespace ResearchVerification.Friedland.SquareH2.ProjectedHead

open Matrix LiteralParameterGlue LiteralAdaptedEquations
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ}

abbrev AxisP (h : ℕ) := Unit ⊕ Fin h

def keep (i : Fin 2) : AxisP h → LA h
  | .inl _ => .inl (1-i)
  | .inr j => .inr j

def cut (i : Fin 2) (y u : LA h → K) : LA h → K :=
  u - (u (.inl i) / y (.inl i)) • y

def project (i : Fin 2) (y u : LA h → K) : AxisP h → K :=
  (cut i y u) ∘ keep i

theorem cut_zero (i : Fin 2) (y u : LA h → K) (hy : y (.inl i) ≠ 0) :
    cut i y u (.inl i) = 0 := by
  simp [cut, div_mul_cancel₀ _ hy]

theorem omit_pivot (i : Fin 2) (w : LA h → K) (hw : w (.inl i)=0) :
    (∑ j, w j) = ∑ j : AxisP h, w (keep i j) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, keep]
  fin_cases i <;> simp_all

def restrictForm (i j : Fin 2) (M : LA h → LA h → K) :
    AxisP h → AxisP h → K := fun r s => M (keep i r) (keep j s)

theorem eval_project (i j : Fin 2) (M : LA h → LA h → K)
    (y z u v : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0) :
    pairEval (restrictForm i j M) (project i y u) (project j z v) =
      pairEval M u v := by
  let A : Matrix (LA h) (LA h) K := M
  have hA : A.mulVec z=0 := funext hr
  have hB : y ᵥ* A=0 := by
    funext l
    change (∑ r, y r * M r l)=0
    simpa only [mul_comm] using hc l
  have drop_eval : pairEval M (cut i y u) (cut j z v) = pairEval M u v := by
    change cut i y u ⬝ᵥ (A *ᵥ cut j z v) = u ⬝ᵥ (A *ᵥ v)
    unfold cut
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hA, smul_zero, sub_zero,
        sub_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec y, hB, zero_dotProduct,
        smul_zero, sub_zero]
  rw [← drop_eval]
  unfold pairEval
  rw [omit_pivot i (fun r => cut i y u r * ∑ l, M r l * cut j z v l)
    (by rw [cut_zero i y u hy, zero_mul])]
  apply Finset.sum_congr rfl
  intro r _
  rw [omit_pivot j (fun l => M (keep i r) l * cut j z v l)
    (by rw [cut_zero j z v hz, mul_zero])]
  rfl

theorem eval_unit (M : LA h → LA h → K) (r s : LA h) :
    pairEval M (Pi.single r 1) (Pi.single s 1)=M r s := by
  let A : Matrix (LA h) (LA h) K := M
  change (Pi.single r 1) ⬝ᵥ (A *ᵥ Pi.single s 1)=A r s
  rw [single_one_dotProduct]
  exact dotProduct_single_one (A r) s

theorem projected_injective (i j : Fin 2) (M : LA h → LA h → K)
    (y z : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0)
    (hm : restrictForm i j M=0) : M=0 := by
  funext r s
  rw [← eval_unit M, ← eval_project i j M y z _ _ hy hz hr hc, hm]
  simp [pairEval]

def adapted (D : Data K a q h k) (b : Fin q) (i j : Fin a → Fin 2)
    (v : Fin (nb a h+nc a h) → K) (p : Fin a) :=
  restrictForm (i p) (j p) (transformed D b (formOf v) p)

structure Chart (D : Data K a q h k) (b : Fin q) where
  i : Fin a → Fin 2
  j : Fin a → Fin 2
  U : Matrix (Fin a) (Fin a) K
  left : U * firstMatrix D b=1
  yp : ∀ p, pureY D b p (.inl (i p)) ≠ 0
  zp : ∀ p, pureZ D b p (.inl (j p)) ≠ 0

variable {D : Data K a q h k} {b : Fin q}

def test (C : Chart D b) (p : Fin a) (u w : LA h → K)
    (M : AxisP h → AxisP h → K) : K :=
  pairEval M (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)

theorem test_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (p : Fin a) (u w : LA h → K) :
    test C p u w (adapted D b C.i C.j v p) =
      pairEval (transformed D b (formOf v) p) u w :=
  eval_project _ _ _ _ _ _ _ (C.yp p) (C.zp p) (y_arm D b v hv p) (z_arm D b v hv p)

theorem actual_zero (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (hm : adapted D b C.i C.j v=0) : v=0 := by
  have H (p : Fin a) : transformed D b (formOf v) p = 0 :=
    projected_injective _ _ _ _ _ (C.yp p) (C.zp p)
      (y_arm D b v hv p) (z_arm D b v hv p) (congrFun hm p)
  funext r
  obtain ⟨⟨t,s,l⟩,rfl⟩ := (localCode (a:=a) (h:=h)).symm.surjective r
  change formOf v t s l = 0
  rw [restore D b (formOf v) C.U C.left t s l]
  simp [H]

abbrev ShortForm (K : Type) (a h : ℕ) :=
  Fin a → AxisP h → AxisP h → K

def mixed (C : Chart D b) (M : ShortForm K a h) (r : Fin a)
    (u w : LA h → K) : K :=
  ∑ p, C.U r p * test C p u w (M p)

theorem mixed_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (r : Fin a) (u w : LA h → K) :
    mixed C (adapted D b C.i C.j v) r u w=pairEval (formOf v r) u w := by
  unfold mixed
  simp_rw [test_actual C v hv]
  unfold pairEval
  have e (s l : LA h) := restore D b (formOf v) C.U C.left r s l
  simp_rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Exactly the pure radial rows, four mixed rows per mark, and the
shared core in its original coordinates. No pivot equation is postulated. -/
structure Rows (C : Chart D b) (e : Fin k → Fin a)
    (v : Fin (nc a h) → K) (M : ShortForm K a h) : Prop where
  radial : ∀ p t, t ≠ p → test C p (pureY D b t) (pureZ D b t) (M p)=0
  y : ∀ t (l : Fin 2), mixed C M (e t) (Pi.single (.inl l) 1) (markZ D t)=0
  z : ∀ t (l : Fin 2), mixed C M (e t) (markY D t) (Pi.single (.inl l) 1)=0
  core : ∀ p (r s : Fin h), M p (.inr r) (.inr s) =
    ∑ i, firstMatrix D b p i * v (crCode (i,r,s))

theorem rows_actual (C : Chart D b) (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (hv : (localMatrix D b).mulVec (HeadCoreJointLift.localVec v z)=0) :
    Rows C e v (adapted D b C.i C.j (HeadCoreJointLift.localVec v z)) := by
  let w := HeadCoreJointLift.localVec v z
  constructor
  · intro p t _
    rw [test_actual C _ hv]
    exact radial_transformed D b w hv p t
  · intro t l
    rw [mixed_actual C _ hv]
    change Pi.single (Sum.inl l : LA h) (1 : K) ⬝ᵥ
      (fun j => ∑ s,formOf w (e t) j s * markZ D t s)=0
    rw [single_one_dotProduct]
    exact mixed_y_original D b w hv e he t l
  · intro t l
    rw [mixed_actual C _ hv]
    unfold pairEval
    have H (r : LA h) :
        (∑ s, formOf w (e t) r s * (Pi.single (.inl l) (1 : K) : LA h → K) s)
          = formOf w (e t) r (.inl l) :=
      dotProduct_single_one (formOf w (e t) r) (.inl l)
    change (∑ r,markY D t r * (∑ s, formOf w (e t) r s *
      (Pi.single (.inl l) (1 : K) : LA h → K) s))=0
    simp_rw [H]
    simpa only [mul_comm] using mixed_z_original D b w hv e he t l
  · intro p r s
    change (∑ i, firstMatrix D b p i * formOf (HeadCoreJointLift.localVec v z)
      i (.inr r) (.inr s)) = _
    simp_rw [form_core]

theorem joint_of_rows (D : Data K a q h k) (C : ∀ b, Chart D b)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (hred : ∀ (v : Fin (nc a h) → K) (M : Fin q → ShortForm K a h),
      (coreMatrix D).mulVec v=0 → (∀ b, Rows (C b) e v (M b)) →
      v=0 ∧ ∀ b, M b=0) :
    ∀ x, (jointMatrix D).mulVec x=0 → x=0 := by
  apply HeadCoreJointLift.kernel
  intro v z hc hz
  let M := fun b => adapted D b (C b).i (C b).j (HeadCoreJointLift.localVec v (z b))
  obtain ⟨hv,hm⟩ := hred v M hc (fun b => rows_actual (C b) e he v (z b) (hz b))
  refine ⟨hv, ?_⟩
  intro b
  have H := actual_zero (C b) _ (hz b) (hm b)
  funext j
  have Hj := congrFun H (finSumFinEquiv (.inl j))
  simpa [HeadCoreJointLift.localVec] using Hj

local instance primeInstance : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

/-- Run the existing modular lift and common polynomial specialization.
The remaining numerical premise is injectivity of the reduced rows. -/
theorem bounded_of_rows (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (hred : ∀ (v : Fin (nc a h) → ZMod 1009) (M : Fin q → ShortForm (ZMod 1009) a h),
      (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (M b)) → v=0 ∧ ∀ b, M b=0) :
    SquareWidthAnchors.BoundedSquare a m :=
  bounded_of_modular a m q h k ha hm hr A (joint_of_rows _ C e he hred)

end ResearchVerification.Friedland.SquareH2.ProjectedHead

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedBorder
section


/-! The two border pivots of adapted-factor-border, section 2. -/
namespace ResearchVerification.Friedland.SquareH2.ProjectedBorder
open Matrix LiteralParameterGlue LiteralAdaptedEquations ProjectedHead
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ} {D : Data K a q h k} {b : Fin q}
abbrev Edge (h : ℕ) := Unit ⊕ (Fin h ⊕ Fin h)
abbrev Border (K : Type) (a h : ℕ) := Edge h × Fin a → K
abbrev MixedRow (k : ℕ) := Fin k × (Fin 2 ⊕ Fin 2)
abbrev Core (K : Type) (a h : ℕ) := Fin (nc a h) → K
abbrev freeCount (a h : ℕ) := 2*h+2-a

def getBorder (M : ShortForm K a h) : Border K a h
  | (.inl _,p) => M p (.inl ()) (.inl ())
  | (.inr (.inl j),p) => M p (.inl ()) (.inr j)
  | (.inr (.inr i),p) => M p (.inr i) (.inl ())

def fill (_C : Chart D b) (v : Core K a h) (z : Border K a h) : ShortForm K a h
  | p,.inl _,.inl _ => z (.inl (),p)
  | p,.inl _,.inr j => z (.inr (.inl j),p)
  | p,.inr i,.inl _ => z (.inr (.inr i),p)
  | p,.inr i,.inr j => ∑ l, firstMatrix D b p l * v (crCode (l,i,j))

def coeff (x y : AxisP h → K) : Edge h → K
  | .inl _ => x (.inl ()) * y (.inl ())
  | .inr (.inl j) => x (.inl ()) * y (.inr j)
  | .inr (.inr i) => x (.inr i) * y (.inl ())

def weightRow (C : Chart D b) (p : Fin a) (u w : LA h → K) : Edge h → K :=
  coeff (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)

theorem expand (C : Chart D b) (v : Core K a h) (z : Border K a h)
    (p : Fin a) (u w : LA h → K) :
    test C p u w (fill C v z p) =
      (∑ j, weightRow C p u w j * z (j,p)) + test C p u w (fill C v 0 p) := by
  simp only [test, pairEval, Fintype.sum_sum_type, Fintype.sum_unique, weightRow,
    coeff, fill, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    mul_zero, zero_add, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm, mul_comm]
  ring

def radial (C : Chart D b) (p : Fin a) : Matrix (Fin a) (Edge h) K :=
  fun t => weightRow C p (pureY D b t) (pureZ D b t)

def radialCore (C : Chart D b) (v : Core K a h) (tp : Fin a × Fin a) : K :=
  test C tp.2 (pureY D b tp.1) (pureZ D b tp.1) (fill C v 0 tp.2)

def mixedArgs (D : Data K a q h k) : MixedRow k → (LA h → K) × (LA h → K)
  | (t,.inl l) => (Pi.single (.inl l) 1,markZ D t)
  | (t,.inr l) => (markY D t,Pi.single (.inl l) 1)

def mixMat (C : Chart D b) (e : Fin k → Fin a) :
    Matrix (MixedRow k) (Edge h × Fin a) K :=
  fun t j => C.U (e t.1) j.2 * weightRow C j.2 (mixedArgs D t).1 (mixedArgs D t).2 j.1

def mixCore (C : Chart D b) (e : Fin k → Fin a) (v : Core K a h) (t : MixedRow k) : K :=
  mixed C (fill C v 0) (e t.1) (mixedArgs D t).1 (mixedArgs D t).2

theorem fill_eq {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) : fill C v (getBorder M) = M := by
  funext p i j
  rcases i with _|i <;> rcases j with _|j
  · rfl
  · rfl
  · rfl
  · exact (H.core p i j).symm

theorem equal_radial (C : Chart D b) (p : Fin a) (M : AxisP h → AxisP h → K) :
    test C p (pureY D b p) (pureZ D b p) M = 0 := by
  have hz : project (C.i p) (pureY D b p) (pureY D b p) = 0 := by
    funext i
    simp [project,cut,C.yp p]
  simp [test,hz,pairEval]

theorem linear_radial {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    blockDiagonal (radial C) *ᵥ getBorder M = - radialCore C v := by
  funext ⟨t,p⟩
  have hr : test C p (pureY D b t) (pureZ D b t) (M p)=0 := by
    by_cases he : t=p
    · subst t
      exact equal_radial C p _
    · exact H.radial p t he
  have hx := expand C v (getBorder M) p (pureY D b t) (pureZ D b t)
  rw [fill_eq H,hr] at hx
  change (∑ j, blockDiagonal (radial C) (t,p) j * getBorder M j) = _
  rw [Fintype.sum_prod_type]
  simp only [blockDiagonal_apply',ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  exact eq_neg_of_add_eq_zero_left hx.symm

theorem linear_mixed {C : Chart D b} {e : Fin k → Fin a} {M : ShortForm K a h}
    {v : Core K a h} (H : Rows C e v M) :
    mixMat C e *ᵥ getBorder M = - mixCore C e v := by
  funext t
  have hr : mixed C M (e t.1) (mixedArgs D t).1 (mixedArgs D t).2=0 := by
    rcases t with ⟨i,l|l⟩
    · exact H.y i l
    · exact H.z i l
  apply eq_neg_of_add_eq_zero_left
  rw [← hr]
  change (∑ j, mixMat C e t j * getBorder M j)+_=_
  rw [Fintype.sum_prod_type_right]
  unfold mixCore mixed
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hx := expand C v (getBorder M) p (mixedArgs D t).1 (mixedArgs D t).2
  rw [fill_eq H] at hx
  rw [hx,mul_add,Finset.mul_sum]
  simp only [mixMat,mul_assoc]

/-- A rank witness at each of the two eliminations. All identities concern
the actual coefficient matrices. No residual rank is assumed here. -/
structure Pivots (C : Chart D b) (e : Fin k → Fin a) where
  P : Fin a → Matrix (Edge h) (Fin a) K
  N : Fin a → Matrix (Edge h) (Fin (freeCount a h)) K
  F : Fin a → Matrix (Fin (freeCount a h)) (Edge h) K
  first : ∀ p, P p * radial C p + N p * F p = 1
  T : Matrix (Fin (freeCount a h) × Fin a) (MixedRow k) K
  second : T * (mixMat C e * blockDiagonal N) = 1

section Algebra
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Z]

theorem two_stage (A : Matrix Y X K) (B : Matrix W X K)
    (P : Matrix X Y K) (N : Matrix X Z K) (F : Matrix Z X K) (T : Matrix Z W K)
    (hP : P*A+N*F=1) (hT : T*(B*N)=1)
    (x : X → K) (u : Y → K) (w : W → K)
    (ha : A *ᵥ x = -u) (hb : B *ᵥ x = -w) :
    x = N *ᵥ (T *ᵥ (B *ᵥ (P *ᵥ u) - w)) - P *ᵥ u := by
  have hx := congrArg (fun M : Matrix X X K => M *ᵥ x) hP
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,ha,mulVec_neg,one_mulVec] at hx
  have hz : N *ᵥ (F *ᵥ x) = x + P *ᵥ u := by
    rw [← sub_eq_iff_eq_add]
    rw [sub_eq_add_neg,add_comm]
    exact hx
  have hw : (B*N) *ᵥ (F *ᵥ x) = B *ᵥ (P *ᵥ u) - w := by
    rw [← mulVec_mulVec,hz,mulVec_add,hb]
    abel
  rw [← hw,mulVec_mulVec _ T,hT,one_mulVec,hz,add_sub_cancel_right]

end Algebra

variable {C : Chart D b} {e : Fin k → Fin a}

def recover (S : Pivots C e) (v : Core K a h) : Border K a h :=
  let y := blockDiagonal S.P *ᵥ radialCore C v
  blockDiagonal S.N *ᵥ (S.T *ᵥ (mixMat C e *ᵥ y - mixCore C e v)) - y

theorem forced (S : Pivots C e) {M : ShortForm K a h} {v : Core K a h}
    (H : Rows C e v M) : M = fill C v (recover S v) := by
  have hP : blockDiagonal S.P * blockDiagonal (radial C) +
      blockDiagonal S.N * blockDiagonal S.F = 1 := by
    rw [← blockDiagonal_mul,← blockDiagonal_mul,← blockDiagonal_add]
    have heq : (fun p => S.P p * radial C p) + (fun p => S.N p * S.F p) = 1 :=
      funext S.first
    rw [heq, blockDiagonal_one]
  have hz : getBorder M = recover S v :=
    two_stage _ _ _ _ _ _ hP S.second _ _ _ (linear_radial H) (linear_mixed H)
  rw [← hz,fill_eq H]

theorem recover_zero (S : Pivots C e) : recover S 0 = 0 := by
  have he : fill C 0 0 = 0 := by
    funext p i j
    rcases i with _|i <;> rcases j with _|j <;> simp [fill]
  have hr : radialCore C 0 = 0 := by
    funext i
    simp [radialCore,he,test,pairEval]
  have hm : mixCore C e 0 = 0 := by
    funext i
    simp [mixCore,he,mixed,test,pairEval]
  simp [recover,hr,hm]

theorem rows_zero (S : Pivots C e) {M : ShortForm K a h}
    (H : Rows C e 0 M) : M=0 := by
  rw [forced S H,recover_zero]
  funext p i j
  rcases i with _|i <;> rcases j with _|j <;> simp [fill]

local instance primeInst : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

theorem bounded_of_core (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (S : ∀ b, Pivots (C b) e)
    (hcore : ∀ v, (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (fill (C b) v (recover (S b) v))) → v=0) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_rows a m q h k ha hm hr A C e he
  intro v M hv hM
  have h0 : v = 0 := by
    apply hcore v hv
    intro b
    rw [← forced (S b) (hM b)]
    exact hM b
  subst v
  exact ⟨rfl,fun b => rows_zero (S b) (hM b)⟩

end ResearchVerification.Friedland.SquareH2.ProjectedBorder

end

-- ResearchVerification.Friedland.BorderNormalForm
section


/-! Exact border conormal normal form. The old-old entries vanish and
the two long arms at the slice's own extra point are zero. The remaining
bilinear form is determined by two old covectors and one corner scalar,
exactly as in the universal width-two border proof. -/

namespace ResearchVerification.Friedland.BorderNormalForm

open scoped BigOperators

variable {K B : Type*} [Field K] [Fintype B]

abbrev Axis (B : Type*) := Fin 2 ⊕ B

def point (t : K) (Y : B → K) : Axis B → K
  | .inl i => if i=0 then 1 else t
  | .inr j => Y j

def leftArm (F : Axis B → Axis B → K) (z : Axis B → K) (j : Axis B) : K :=
  ∑ k, F j k * z k

def rightArm (F : Axis B → Axis B → K) (y : Axis B → K) (k : Axis B) : K :=
  ∑ j, F j k * y j

def eval (F : Axis B → Axis B → K) (y z : Axis B → K) : K :=
  ∑ j, ∑ k, F j k * y j * z k

/-- The head covector vanishing at (1,t), padded by zero on the old axis. -/
def head (t : K) : Axis B → K
  | .inl i => if i=0 then -t else 1
  | .inr _ => 0

/-- A padded old covector corrected to vanish at (1,t,Y). -/
def tail (Y p : B → K) : Axis B → K
  | .inl i => if i=0 then -(∑ j, p j * Y j) else 0
  | .inr j => p j

theorem head_at_point (t : K) (Y : B → K) :
    ∑ j, head (B:=B) t j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]

theorem tail_at_point (t : K) (Y p : B → K) :
    ∑ j, tail Y p j * point t Y j = 0 := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point]

/-- Every actual border conormal slice has precisely the stated normal
form. This uses the actual old-old zero restriction, not a dimension count. -/
theorem normal_form (F : Axis B → Axis B → K) (t s : K) (Y Z : B → K)
    (hOld : ∀ j k : B, F (.inr j) (.inr k) = 0)
    (hL : ∀ j, leftArm F (point s Z) j = 0)
    (hR : ∀ k, rightArm F (point t Y) k = 0) :
    ∃ p q : B → K, ∃ c : K, ∀ j k,
      F j k = head t j * tail Z p k + tail Y q j * head s k +
        c * head t j * head s k := by
  let p : B → K := fun k => F (.inl 1) (.inr k)
  let q : B → K := fun j => F (.inr j) (.inl 1)
  let c : K := F (.inl 1) (.inl 1)
  have hp (k : B) : F (.inl 0) (.inr k) = -t * p k := by
    have h := hR (.inr k)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, p] at h ⊢
    linear_combination h
  have hq (j : B) : F (.inr j) (.inl 0) = -s * q j := by
    have h := hL (.inr j)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, hOld, q] at h ⊢
    linear_combination h
  have h10 : F (.inl 1) (.inl 0) = -(∑ k, p k*Z k) - c*s := by
    have h := hL (.inl 1)
    simp [leftArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, p, c] at h ⊢
    linear_combination h
  have h01 : F (.inl 0) (.inl 1) = -(∑ j, q j*Y j) - c*t := by
    have h := hR (.inl 1)
    simp [rightArm, point, Fintype.sum_sum_type, Fin.sum_univ_two, q, c] at h ⊢
    linear_combination h
  have hsum : ∑ k, F (.inl 0) (.inr k) * Z k = -t * (∑ k, p k * Z k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp]
    ring
  have h00 : F (.inl 0) (.inl 0) =
      t*(∑ k, p k*Z k)+s*(∑ j, q j*Y j)+c*t*s := by
    have h := hL (.inl 0)
    simp [leftArm, Fintype.sum_sum_type, Fin.sum_univ_two, point] at h
    rw [hsum, h01] at h
    linear_combination h
  refine ⟨p,q,c,?_⟩
  intro j k
  rcases j with j | j <;> rcases k with k | k
  · fin_cases j <;> fin_cases k <;>
      simp [head, tail, h00, h01, h10, c] <;> ring
  · fin_cases j <;> simp [head, tail, hp, p]
  · fin_cases k <;> simp [head, tail, hq, q, mul_comm]
  · simp [head, tail, hOld]

/-- At a second extra point, the normal form gives the exact difference
equation before any division by head slopes. -/
theorem evaluate_normal (F : Axis B → Axis B → K) (t s : K)
    (Y Z p q : B → K) (c : K)
    (h : ∀ j k, F j k = head t j * tail Z p k +
      tail Y q j * head s k + c * head t j * head s k)
    (t' s' : K) (Y' Z' : B → K) :
    eval F (point t' Y') (point s' Z') =
      (t'-t)*(∑ k, p k*(Z' k-Z k)) +
      (s'-s)*(∑ j, q j*(Y' j-Y j)) + c*(t'-t)*(s'-s) := by
  have hh (u v : K) (A : B → K) :
      (∑ j, head (B:=B) u j * point v A j) = v-u := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, head, point]
    ring
  have ht (u : K) (A p A' : B → K) :
      (∑ j, tail A p j * point u A' j) = ∑ j, p j*(A' j-A j) := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, tail, point, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have prodSum (f g : Axis B → K) :
      (∑ j, ∑ k, f j * g k * point t' Y' j * point s' Z' k) =
      (∑ j, f j*point t' Y' j)*(∑ k, g k*point s' Z' k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have H :
      eval F (point t' Y') (point s' Z') =
      (∑ j, ∑ k, head t j * tail Z p k * point t' Y' j * point s' Z' k) +
      (∑ j, ∑ k, tail Y q j * head s k * point t' Y' j * point s' Z' k) +
      c*(∑ j, ∑ k, head t j * head s k * point t' Y' j * point s' Z' k) := by
    unfold eval
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [h]
    ring
  simp only [H, prodSum, hh, ht]
  ring


end ResearchVerification.Friedland.BorderNormalForm

end

-- ResearchVerification.Friedland.ReservedBorder
section


/-! Simultaneous elimination of the reserved old coordinates in the
even first-axis width-two construction. In lieu of divided-difference
Vandermonde elimination, use one explicit specialization per slice and
the product of their actual determinant polynomials. -/

namespace ResearchVerification.Friedland.ReservedBorder

open MvPolynomial
open scoped BigOperators
open CommonBorderGlue

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

abbrev Coeff (B : Type) := Option (B ⊕ B)
abbrev Param (I B : Type) := I × (B ⊕ B)
abbrev Other (i : I) := {j : I // j ≠ i}

/-- The actual divided-difference matrix of one slice, with the first
column corresponding to the corner scalar. -/
noncomputable def localMatrix (t s : I → ℂ) (i : I) :
    Matrix (Other i) (Coeff B) (MvPolynomial (Param I B) ℂ) :=
  fun j c => match c with
    | none => 1
    | some (.inl b) =>
        C ((s j-s i)⁻¹) * (X (j.val,Sum.inl b)-X (i,Sum.inl b))
    | some (.inr b) =>
        C ((t j-t i)⁻¹) * (X (j.val,Sum.inr b)-X (i,Sum.inr b))

/-- An explicit independent row for each reserved coefficient, after
subtracting the row corresponding to the corner coefficient. -/
theorem ideal_transpose_surjective (i : I) (e : Other i ≃ Coeff B) :
    Function.Surjective
      (fun w : Other i → ℂ =>
        fun c : Coeff B => ∑ j, (if c=none ∨ e j=c then (1:ℂ) else 0)*w j) := by
  intro T
  let v : Coeff B → ℂ := fun c =>
    match c with
    | none => T none - ∑ b : B ⊕ B, T (some b)
    | some b => T (some b)
  refine ⟨fun j => v (e j), ?_⟩
  funext c
  have h := e.sum_comp (fun d : Coeff B => (if c=none ∨ d=c then (1:ℂ) else 0)*v d)
  change (∑ j : Other i, (if c=none ∨ e j=c then (1:ℂ) else 0)*v (e j)) = T c
  rw [h]
  cases c with
  | none =>
    simp [Fintype.sum_option, v]
  | some b =>
    simp [v, ite_mul, Finset.sum_ite_eq']

/-- For each fixed slice independently, choose actual tails realizing
the ideal local matrix. All other slices share these same variables. -/
theorem local_specialization (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (i : I) (e : Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  let x : Param I B → ℂ := fun z =>
    if h : z.1 ≠ i then
      if e ⟨z.1,h⟩ = some z.2 then
        z.2.elim (fun _ => s z.1-s i) (fun _ => t z.1-t i)
      else 0
    else 0
  have hxi (b : B ⊕ B) : x (i,b)=0 := by simp [x]
  have he (j : Other i) (c : Coeff B) :
      eval x (localMatrix t s i j c) =
        if c=none ∨ e j=c then 1 else 0 := by
    cases c with
    | none => simp [localMatrix]
    | some c =>
      cases c with
      | inl b =>
        have hn : s j-s i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (hs h))
        by_cases h : e j=some (Sum.inl b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
      | inr b =>
        have hn : t j-t i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (ht h))
        by_cases h : e j=some (Sum.inr b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
  refine ⟨x,?_⟩
  have H := ideal_transpose_surjective i e
  intro T
  obtain ⟨v,hv⟩ := H T
  refine ⟨v,?_⟩
  funext c
  have h := congrFun hv c
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, he] using h

/-- Finite product of the nonzero polynomials, with varying column type,
gives a single actual parameter tuple making all slices injective. -/
theorem simultaneous (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  classical
  choose z hz using fun i => local_specialization t s ht hs i (e i)
  choose Q hQ hgood using fun i =>
    surjectivity_polynomial ((localMatrix t s i).transpose) (z i) (hz i)
  have hprod : (∏ i, Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  have hex : ∃ x : Param I B → ℂ, eval x (∏ i, Q i) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [hn x, map_zero]
  obtain ⟨x,hx⟩ := hex
  have hvals : (∏ i, eval x (Q i)) ≠ 0 := by simpa only [map_prod] using hx
  exact ⟨x,fun i => hgood i x (Finset.prod_ne_zero_iff.mp hvals i (Finset.mem_univ i))⟩

/-- A transpose right inverse gives an actual left inverse; this does
not assume the independently chosen local matrices are the same. -/
theorem kernel_zero (t s : I → ℂ) (x : Param I B → ℂ) (i : I)
    (h : Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec)
    (f : Coeff B → ℂ)
    (hf : ((localMatrix t s i).map (eval x)).mulVec f = 0) : f=0 := by
  let M := (localMatrix t s i).map (eval x)
  have h' : Function.Surjective M.transpose.mulVec := h
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h'
  have hL : A.transpose * M = 1 := by
    have H := congrArg Matrix.transpose hA
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using H
  calc
    f = (1 : Matrix (Coeff B) (Coeff B) ℂ).mulVec f := by simp
    _ = (A.transpose*M).mulVec f := by rw [hL]
    _ = A.transpose.mulVec (M.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [show M.mulVec f=0 from hf]; simp

/-- The same actual long tails work for every slice, and every kernel
of the full reserved-coordinate equation is zero. -/
theorem all_reserved_kernels_zero (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I, ∀ f : Coeff B → ℂ,
      ((localMatrix t s i).map (eval x)).mulVec f=0 → f=0 := by
  obtain ⟨x,hx⟩ := simultaneous t s ht hs e
  exact ⟨x,fun i f hf => kernel_zero t s x i (hx i) f hf⟩


end ResearchVerification.Friedland.ReservedBorder

end

-- ResearchVerification.Friedland.EvenBorderConormal
section



/-! Even first-axis universal border conormal elimination, using actual
paired first factors and shared long tails. The cardinal equivalences
encode a = 2s and reserve = s-1, with no limit on the number of free
old coordinates. -/

namespace ResearchVerification.Friedland.EvenBorderConormal

open scoped BigOperators
open BorderNormalForm

variable {K : Type*} [Field K]

theorem paired_zero (t s x y : K) (h : t≠s)
    (h0 : x+y=0) (h1 : t*x+s*y=0) : x=0 ∧ y=0 := by
  have hmul : (t-s)*x=0 := by linear_combination h1-s*h0
  have hx : x=0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hx,by simpa [hx] using h0⟩

variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D]

abbrev Slice (G : Type) := G × Fin 2
abbrev Old (C D : Type) := C ⊕ D

/-- All equations below are literal evaluations at extra points or at
the old points with first factor e_(g,0)+e_(g,1) and both long factors
equal to the free-coordinate unit d. -/
theorem even_conormal
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    ∃ t : Slice G → ℂ, ∃ Y Z : Slice G → Old C D → ℂ,
      ∀ F : Slice G → Axis (Old C D) → Axis (Old C D) → ℂ,
      (∀ i j k, F i (.inr j) (.inr k)=0) →
      (∀ i j, leftArm (F i) (point (t i) (Z i)) j=0) →
      (∀ i k, rightArm (F i) (point (t i) (Y i)) k=0) →
      (∀ i j, eval (F i) (point (t j) (Y j)) (point (t j) (Z j))=0) →
      (∀ g d h, F (g,0) (.inl h) (.inr (.inr d))+
        F (g,1) (.inl h) (.inr (.inr d))=0) →
      (∀ g d h, F (g,0) (.inr (.inr d)) (.inl h)+
        F (g,1) (.inr (.inr d)) (.inl h)=0) →
      F=0 := by
  classical
  let t : Slice G → ℂ := fun i => ((Fintype.equivFin (Slice G) i).val : ℂ)
  have ht : Function.Injective t := by
    intro i j hij
    apply (Fintype.equivFin (Slice G)).injective
    apply Fin.ext
    change ((Fintype.equivFin (Slice G) i).val : ℂ) =
      ((Fintype.equivFin (Slice G) j).val : ℂ) at hij
    exact_mod_cast hij
  obtain ⟨z,hz⟩ := ReservedBorder.all_reserved_kernels_zero t t ht ht e
  let Y : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inr b)) (fun _ => 0)
  let Z : Slice G → Old C D → ℂ := fun i k =>
    k.elim (fun b => z (i,.inl b)) (fun _ => 0)
  refine ⟨t,Y,Z,?_⟩
  intro F hOld hL hR hRad hP hQ
  choose p q c hform using fun i =>
    normal_form (F i) (t i) (t i) (Y i) (Z i) (hOld i) (hL i) (hR i)
  have hpFree (i : Slice G) (d : D) : p i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hP g d 1
    have h1 := hP g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * p (g,0) (.inr d)+t (g,1)*p (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hqFree (i : Slice G) (d : D) : q i (.inr d)=0 := by
    obtain ⟨g,b⟩ := i
    have h0 := hQ g d 1
    have h1 := hQ g d 0
    rw [hform,hform] at h0 h1
    simp [head,tail] at h0 h1
    have H : t (g,0) * q (g,0) (.inr d)+t (g,1)*q (g,1) (.inr d)=0 := by
      linear_combination -h1
    have hne : t (g,0)≠t (g,1) := by
      intro he
      have he' := ht he
      have hn : (0:Fin 2)=(1:Fin 2) := congrArg Prod.snd he'
      exact (by decide : (0:Fin 2)≠1) hn
    obtain ⟨hA,hB⟩ := paired_zero _ _ _ _ hne h0 H
    fin_cases b
    · exact hA
    · exact hB
  have hreserved (i : Slice G) :
      ∀ f : ReservedBorder.Coeff C → ℂ,
        f none=c i →
        (∀ b, f (some (.inl b))=p i (.inl b)) →
        (∀ b, f (some (.inr b))=q i (.inl b)) → f=0 := by
    intro f hf hp hq
    apply hz i f
    funext j
    let δ : ℂ := t j-t i
    have hd : δ≠0 := sub_ne_zero.mpr (fun hh => j.property (ht hh))
    let P : ℂ := ∑ b : C, p i (.inl b)*(z (j.val,.inl b)-z (i,.inl b))
    let Q : ℂ := ∑ b : C, q i (.inl b)*(z (j.val,.inr b)-z (i,.inr b))
    have hval := hRad i j.val
    rw [evaluate_normal (F i) (t i) (t i) (Y i) (Z i)
      (p i) (q i) (c i) (hform i)] at hval
    have hPsum : (∑ b : Old C D, p i b*(Z j b-Z i b))=P := by
      simp [Z,P,Fintype.sum_sum_type]
    have hQsum : (∑ b : Old C D, q i b*(Y j b-Y i b))=Q := by
      simp [Y,Q,Fintype.sum_sum_type]
    rw [hPsum,hQsum] at hval
    change δ*P+δ*Q+c i*δ*δ=0 at hval
    have hmul : δ*(P+Q+c i*δ)=0 := by linear_combination hval
    have hlin := (mul_eq_zero.mp hmul).resolve_left hd
    have hpSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))=δ⁻¹*P := by
      unfold P
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have hqSum :
        (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b))=δ⁻¹*Q := by
      unfold Q
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    change (((ReservedBorder.localMatrix t t i).map (MvPolynomial.eval z)).mulVec f) j=0
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Fintype.sum_option,
      ReservedBorder.localMatrix,map_one,one_mul,hf,Fintype.sum_sum_type,
      map_mul,MvPolynomial.eval_C,map_sub,MvPolynomial.eval_X,hp,hq]
    change c i+((∑ b : C, δ⁻¹*(z (j.val,.inl b)-z (i,.inl b))*p i (.inl b))+
      (∑ b : C, δ⁻¹*(z (j.val,.inr b)-z (i,.inr b))*q i (.inl b)))=0
    rw [hpSum,hqSum]
    calc
      _ = δ⁻¹*(P+Q+c i*δ) := by field_simp [hd]; ring
      _ = 0 := by rw [hlin,mul_zero]
  have hall (i : Slice G) : p i=0 ∧ q i=0 ∧ c i=0 := by
    let f : ReservedBorder.Coeff C → ℂ := fun x =>
      match x with
      | none => c i
      | some (.inl b) => p i (.inl b)
      | some (.inr b) => q i (.inl b)
    have h := hreserved i f rfl (fun _ => rfl) (fun _ => rfl)
    refine ⟨?_,?_,?_⟩
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inl b))
      · exact hpFree i d
    · funext b
      rcases b with b | d
      · exact congrFun h (some (.inr b))
      · exact hqFree i d
    · exact congrFun h none
  funext i j k
  obtain ⟨hp,hq,hc⟩ := hall i
  rw [hform,hp,hq,hc]
  cases j <;> cases k <;> simp [tail]


end ResearchVerification.Friedland.EvenBorderConormal

end

-- ResearchVerification.Friedland.EvenBorderWitness
section



/-! Actual polynomial border witness for arbitrary even first axis.
All old points are paired unit points on the free coordinates; the
extra points are the actual normal-form heads and reserved tails. -/

namespace ResearchVerification.Friedland.EvenBorderWitness

open GroupedCollisionGlue
open EvenBorderConormal
open scoped BigOperators

section Basis

variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]

def unit {A : Type*} [DecidableEq A] (a : A) (b : A) : K :=
  if b=a then 1 else 0

omit [DecidableEq J] [DecidableEq C] in
theorem eval_first (F : I × J × C → K) (i : I) (y : J → K) (z : C → K) :
    eval3 F (unit i) y z = ∑ j, ∑ k, F (i,j,k)*y j*z k := by
  unfold eval3
  rw [Fintype.sum_prod_type]
  calc
    (∑ h : I, ∑ q : J × C, F (h,q)*unit i h*y q.1*z q.2) =
        ∑ h : I, if h=i then ∑ q : J × C, F (i,q)*y q.1*z q.2 else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=i
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp [Fintype.sum_prod_type]

omit [DecidableEq C] in
theorem eval_first_second (F : I × J × C → K) (i : I) (j : J) (z : C → K) :
    eval3 F (unit i) (unit j) z = ∑ k, F (i,j,k)*z k := by
  rw [eval_first]
  calc
    (∑ h : J, ∑ k : C, F (i,h,k)*unit j h*z k) =
        ∑ h : J, if h=j then ∑ k : C, F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=j
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp

omit [DecidableEq J] in
theorem eval_first_third (F : I × J × C → K) (i : I) (y : J → K) (k : C) :
    eval3 F (unit i) y (unit k) = ∑ j, F (i,j,k)*y j := by
  rw [eval_first]
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]

theorem eval_basis (F : I × J × C → K) (i : I) (j : J) (k : C) :
    eval3 F (unit i) (unit j) (unit k)=F (i,j,k) := by
  rw [eval_first_second]
  simp [unit,mul_ite]

omit [DecidableEq I] [DecidableEq J] [DecidableEq C] in
theorem eval_add_first (F : I × J × C → K) (u v : I → K) (y : J → K) (z : C → K) :
    eval3 F (u+v) y z=eval3 F u y z+eval3 F v y z := by
  unfold eval3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.add_apply]
  ring

end Basis

variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The first dimension is 2*card G, the reserve has card C=card G-1,
and the number of old points is card G*card D. Extra points number
2*card G. The exact cardinality equality is encoded by e. -/
theorem even_border
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    TensorBorderGlue.BorderWitness (A:=Slice G) (B:=Old C D) (H:=Fin 2)
      (R:=G × D) (S:=Slice G) := by
  classical
  obtain ⟨t,Y₀,Z₀,h⟩ := even_conormal (D:=D) e
  let E : BorderNormalForm.Axis (Old C D) ≃ TensorBorderGlue.Axis (Old C D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt (G×D) (Slice G) → Slice G → ℂ := fun p =>
    match p with
    | .inl (g,_) => unit (g,0)+unit (g,1)
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)
  let Z : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Z₀ i) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · rintro ⟨g,d⟩ j
    simp [Y,unit]
  · rintro ⟨g,d⟩ j
    simp [Z,unit]
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : Slice G → BorderNormalForm.Axis (Old C D) →
        BorderNormalForm.Axis (Old C D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : Slice G) (j k : Old C D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : Slice G) (j : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point (t i) (Z₀ i)) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point (t i) (Z₀ i) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point (t i) (Z₀ i) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : Slice G) (k : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (Y₀ i)) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (Y₀ i) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : Slice G) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (Y₀ j))
          (BorderNormalForm.point (t j) (Z₀ j))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (Y₀ j) (E.symm b))
        (fun c => BorderNormalForm.point (t j) (Z₀ j) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old C D), ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (Y₀ j) (E.symm b)*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
          simpa using hs.trans H
    have hp (g : G) (d : D) (j : Fin 2) :
        F (g,0) (.inl j) (.inr (.inr d))+
        F (g,1) (.inl j) (.inr (.inr d))=0 := by
      have H := hL (.inl (g,d)) (unit (.inr j))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inr j)) (unit (.inl (.inr d)))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hq (g : G) (d : D) (k : Fin 2) :
        F (g,0) (.inr (.inr d)) (.inl k)+
        F (g,1) (.inr (.inr d)) (.inl k)=0 := by
      have H := hR (.inl (g,d)) (unit (.inr k))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inl (.inr d))) (unit (.inr k))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hF := h F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H


end ResearchVerification.Friedland.EvenBorderWitness

end

-- ResearchVerification.Friedland.EvenSquareGrowth
section



/-! Arbitrary even first-axis width-two growth. Extra old points can be
added without changing the original certificate. This module connects
the universal even border construction to the exact H2 rank and grid. -/

namespace ResearchVerification.Friedland.EvenSquareGrowth

open TensorBorderGlue
open MvPolynomial
open scoped BigOperators

section Padding

variable {A B H R S P : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] [Fintype P]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

def padPoint (t : Pt R S) : Pt (R ⊕ P) S :=
  t.elim (fun r => .inl (.inl r)) Sum.inr

def padCol (c : FullCol A B H R S) : FullCol A B H (R ⊕ P) S :=
  (padPoint c.1,c.2)

/-- Retain every original point and add arbitrarily many zero old points.
The original projected tangent columns are unchanged. -/
theorem pad_border (hb : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    BorderWitness (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S) := by
  classical
  obtain ⟨x,hx⟩ := hb
  let x' : Param A B H (R ⊕ P) S → ℂ := fun p => match p with
    | .inl (.inl r,d) => x (.inl (r,d))
    | .inl (.inr _,_) => 0
    | .inr v => x (.inr v)
  have hX (t : Pt R S) (i : A) :
      eval x' (xp (padPoint (P:=P) t) i) = eval x (xp t i) := by
    cases t <;> simp [x',xp,padPoint]
  have hY (t : Pt R S) (j : Axis B H) :
      eval x' (yp (padPoint (P:=P) t) j) = eval x (yp t j) := by
    cases t <;> cases j <;> simp [x',yp,padPoint]
  have hZ (t : Pt R S) (k : Axis B H) :
      eval x' (zp (padPoint (P:=P) t) k) = eval x (zp t k) := by
    cases t <;> cases k <;> simp [x',zp,padPoint]
  have he (q : FullRow A B H) (c : FullCol A B H R S) :
      eval x' (fullMatrix q (padCol (P:=P) c)) = eval x (fullMatrix q c) := by
    rcases q with ⟨i,j,k⟩
    rcases c with ⟨t,d⟩
    rcases d with i'|j'|k'
    · by_cases hh : i'=i <;> simp [padCol,fullMatrix,hh,hY,hZ]
    · by_cases hh : j'=j <;> simp [padCol,fullMatrix,hh,hX,hZ]
    · by_cases hh : k'=k <;> simp [padCol,fullMatrix,hh,hX,hY]
  refine ⟨x',?_⟩
  intro T
  obtain ⟨v,hv⟩ := hx T
  let w : FullCol A B H (R ⊕ P) S → ℂ := fun d =>
    ∑ c : FullCol A B H R S, if padCol c=d then v c else 0
  refine ⟨w,?_⟩
  funext q
  change (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S)).submatrix
    newRow id).map (eval x')).mulVec
      (fun d => ∑ c : FullCol A B H R S, if padCol c=d then v c else 0) q=T q
  rw [mulVec_column_extension]
  simp only [Matrix.map_apply,Matrix.submatrix_apply,id_eq,he]
  exact congrFun hv q

end Padding

/-- The rank budget provides the necessary integer number of old points
for the paired even construction: s(m-s+1). -/
theorem paired_budget (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m) :
    s*(m-(s-1)) ≤ SquareWidthAnchors.expected (2*s) m := by
  have H := SquareWidthAnchors.expected_border_budget (2*s) m (by omega) hm
  have he : 2*m-2*s+2 = 2*(m-(s-1)) := by omega
  rw [he] at H
  have H' : 4*(s*(m-(s-1))) ≤ 4*SquareWidthAnchors.expected (2*s) m := by
    calc
      _ = 2*s*(2*(m-(s-1))) := by ring
      _ ≤ _ := H
  omega

/-- The exact even-axis width-two step of the official bounded square
predicate, for every s>=2 and m>=2s, whenever the rank grows by 2s. -/
theorem even_width_step (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m)
    (hr : SquareWidthAnchors.expected (2*s) (m+2) =
      SquareWidthAnchors.expected (2*s) m+2*s)
    (hb : SquareWidthAnchors.BoundedSquare (2*s) m) :
    SquareWidthAnchors.BoundedSquare (2*s) (m+2) := by
  classical
  let G := Fin s
  let C := Fin (s-1)
  let D := Fin (m-(s-1))
  let A := EvenBorderConormal.Slice G
  let B := EvenBorderConormal.Old C D
  let r := SquareWidthAnchors.expected (2*s) m
  let P := Fin (r-s*(m-(s-1)))
  let R := (G × D) ⊕ P
  have hbudget : s*(m-(s-1)) ≤ r := paired_budget s m hs hm
  let ea : Fin (2*s) ≃ A := Fintype.equivOfCardEq (by
    simp [A,G,EvenBorderConormal.Slice,Nat.mul_comm])
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,C,D,EvenBorderConormal.Old]
    omega)
  let er : Fin r ≃ R := Fintype.equivOfCardEq (by
    simp [R,G,D,P]
    omega)
  have e (i : A) : ReservedBorder.Other i ≃ ReservedBorder.Coeff C :=
    Fintype.equivOfCardEq (by
      change Fintype.card {j : A // ¬j=i} = Fintype.card (Option (C ⊕ C))
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp [A,G,C,EvenBorderConormal.Slice]
      omega)
  have hborder0 := EvenBorderWitness.even_border (G:=G) (C:=C) (D:=D) e
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R) (S:=A) :=
    pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R :=
    GenericSquareGrowth.reindex ea.symm eb.symm er.symm (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s) (m+2)) ≃ Pt R A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er,
        ← Fintype.card_congr ea]
      simp [r])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex ea eB eR hfull)

/-- For a fixed even first axis the finite anchor witnesses are now the
only additional hypotheses of the all-width conclusion. -/
theorem even_all_widths_of_anchors (s : ℕ) (hs : 2 ≤ s)
    (hseed : ∀ m, SquareWidthAnchors.Anchor (2*s) m →
      m ≤ 2*s+2*s*(2*s-2)*(2*s-2)+1 → SquareWidthAnchors.BoundedSquare (2*s) m) :
    ∀ m, 2*s ≤ m → SquareWidthAnchors.BoundedSquare (2*s) m := by
  exact SquareWidthAnchors.all_widths_of_anchors (2*s) (by omega)
    (SquareWidthAnchors.BoundedSquare (2*s)) hseed
    (fun m hm hr hb => even_width_step s m hs hm hr hb)


end ResearchVerification.Friedland.EvenSquareGrowth

end

-- ResearchVerification.Friedland.OddBorderPolynomial
section


/-! Polynomial elimination for the odd first-axis width-two border.
The actual divided differences are retained. A nonzero polynomial of
degree < 2s cannot vanish at 2s distinct other heads. High-degree
reserved coefficients vanish first; the low coefficients give exactly
the coupled-coordinate relation. -/

namespace ResearchVerification.Friedland.OddBorderPolynomial

open Polynomial
open scoped BigOperators

noncomputable def dd (t : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n+1 => X * dd t n + C (t^n)

theorem dd_eval (t x : ℂ) (n : ℕ) :
    (x-t)*(dd t n).eval x = x^n-t^n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd,eval_add,eval_mul,eval_X,eval_C,pow_succ]
    calc
      _ = x*((x-t)*(dd t n).eval x)+(x-t)*t^n := by ring
      _ = _ := by rw [ih]; ring

theorem dd_coeff (t : ℂ) (n k : ℕ) :
    (dd t n).coeff k = if k<n then t^(n-1-k) else 0 := by
  induction n generalizing k with
  | zero => simp [dd]
  | succ n ih =>
    cases k with
    | zero =>
      rw [dd,coeff_add,coeff_X_mul_zero,zero_add,coeff_C]
      simp
    | succ k =>
      rw [dd,coeff_add,coeff_X_mul,ih]
      have he : n-1-k = n+1-1-(k+1) := by omega
      simp only [coeff_C,Nat.succ_ne_zero,if_false,add_zero,Nat.succ_lt_succ_iff,he]

noncomputable def shifted (t : ℂ) (n : ℕ) : Polynomial ℂ :=
  (X+C t)*dd t n

theorem shifted_coeff_zero (t : ℂ) (n : ℕ) (hn : 0<n) :
    (shifted t n).coeff 0 = t^n := by
  rw [shifted,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul,dd_coeff,if_pos hn]
  rw [Nat.sub_zero,← pow_succ',show n-1+1=n by omega]

theorem shifted_coeff_succ (t : ℂ) (n k : ℕ) :
    (shifted t n).coeff (k+1) =
      (if k<n then t^(n-1-k) else 0) +
        t*(if k+1<n then t^(n-1-(k+1)) else 0) := by
  simp [shifted,add_mul,dd_coeff]

theorem shifted_above (t : ℂ) (n k : ℕ) (h : n<k) :
    (shifted t n).coeff k = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [shifted_coeff_succ]
  simp [show ¬j<n by omega,show ¬j+1<n by omega]

theorem shifted_top (t : ℂ) (n : ℕ) (h : 0<n) :
    (shifted t n).coeff n=1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [shifted_coeff_succ]
  simp

/-- A finite triangular family, indexed by distinct top coefficients. -/
theorem triangular_zero {I : Type*} [Fintype I]
    (d : I → ℕ) (hd : Function.Injective d)
    (f : I → ℂ) (P : I → Polynomial ℂ) (Q : Polynomial ℂ)
    (hdiag : ∀ i, (P i).coeff (d i)=1)
    (habove : ∀ i k, d i<k → (P i).coeff k=0)
    (hQ : ∀ i, Q.coeff (d i)=0)
    (h : Q+∑ i, C (f i)*P i=0) : f=0 := by
  classical
  by_contra hn
  have hne : ∃ i, f i≠0 := by
    by_contra! he
    exact hn (funext he)
  let S := Finset.univ.filter (fun i : I => f i≠0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,by simp [S,hi]⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S d hs
  have hfi : f i≠0 := (Finset.mem_filter.mp hi).2
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (d i)) h
  simp only [coeff_add,finsetSum_coeff,coeff_C_mul,coeff_zero,hQ,zero_add] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · exact hfi (by simpa [hdiag] using hcoeff)
  · intro j _ hj
    by_cases hf : f j=0
    · simp [hf]
    · have hjS : j∈S := by simp [S,hf]
      have hlt : d j<d i := lt_of_le_of_ne (hmax j hjS)
        (fun he => hj (hd he))
      simp [habove j _ hlt]
  · intro him
    exact (him (Finset.mem_univ i)).elim

noncomputable def low (s : ℕ) (t c pstar qstar : ℂ) (p : Fin (s-1) → ℂ) :
    Polynomial ℂ :=
  C c*(X+C t) + C pstar + C qstar*shifted t 3 +
    ∑ b, C (p b)*dd t (b.val+3)

noncomputable def equation (s : ℕ) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) : Polynomial ℂ :=
  low s t c pstar qstar p + ∑ b, C (q b)*shifted t (s+1+b.val)

theorem low_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p : Fin (s-1) → ℂ) (k : ℕ) (hk : s<k) :
    (low s t c pstar qstar p).coeff k=0 := by
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff]
  have hk0 : k≠0 := by omega
  have hk1 : 1≠k := by omega
  simp only [coeff_X,coeff_C,hk0,hk1,if_false,add_zero,mul_zero,zero_add,
    shifted_above t 3 k (by omega : 3<k)]
  apply Finset.sum_eq_zero
  intro b _
  have hlt := b.isLt
  simp [dd_coeff,show ¬k<b.val+3 by omega]

theorem equation_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (k : ℕ) (hk : 2*s-1<k) :
    (equation s t c pstar qstar p q).coeff k=0 := by
  simp only [equation,coeff_add,finsetSum_coeff,coeff_C_mul,
    low_above s hs t c pstar qstar p k (by omega : s<k),zero_add]
  apply Finset.sum_eq_zero
  intro b _
  have hb := b.isLt
  rw [shifted_above t _ _ (by omega),mul_zero]

/-- Root-count argument for the actual 2s other heads, with no
assumption of generic independence. -/
theorem equation_zero_of_roots (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (nodes : Fin (2*s) → ℂ)
    (hinj : Function.Injective nodes)
    (hroots : ∀ i, (equation s t c pstar qstar p q).eval (nodes i)=0) :
    equation s t c pstar qstar p q=0 := by
  classical
  let P := equation s t c pstar qstar p q
  have hdeg : P.natDegree ≤ 2*s-1 :=
    natDegree_le_iff_coeff_eq_zero.mpr (equation_above s hs t c pstar qstar p q)
  by_contra hP
  let S : Finset ℂ := Finset.univ.map ⟨nodes,hinj⟩
  have hS : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots hP).mpr (hroots i)
  have H := (Finset.card_le_card hS).trans
    ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  have hcard : S.card=2*s := by simp [S]
  omega

/-- The high reserved coefficients disappear before the coupled
coordinate is examined. The relation pstar=t^3*qstar is necessary,
and becomes sufficient for eliminating all reserve terms once both
coupled coordinates are killed. -/
theorem coupled_relation (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c pstar qstar p q=0) :
    q=0 ∧ pstar=t^3*qstar := by
  have hq : q=0 := by
    apply triangular_zero (fun b : Fin (s-1) => s+1+b.val)
      (fun i j h => Fin.ext (by dsimp at h; omega)) q (fun b => shifted t (s+1+b.val))
      (low s t c pstar qstar p)
    · intro b
      exact shifted_top t _ (by omega)
    · intro b k hk
      exact shifted_above t _ _ hk
    · intro b
      exact low_above s hs t c pstar qstar p _ (by omega)
    · exact h
  have hlow : low s t c pstar qstar p=0 := by simpa [equation,hq] using h
  have h0 := congrArg (fun P : Polynomial ℂ => P.coeff 0) hlow
  have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff,coeff_zero] at h0 h1
  simp [dd_coeff,shifted_coeff_zero] at h0
  simp [dd_coeff,shifted_coeff_succ] at h1
  have hsum : (∑ b : Fin (s-1), p b*t^(b.val+2)) =
      t*(∑ b : Fin (s-1), p b*t^(b.val+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [show b.val+2=b.val+1+1 by omega,pow_succ]
    ring
  rw [hsum] at h0
  exact ⟨hq,by linear_combination h0-t*h1⟩

theorem reserved_zero (s : ℕ) (hs : 3 ≤ s) (t c : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c 0 0 p q=0) :
    p=0 ∧ q=0 ∧ c=0 := by
  obtain ⟨hq,_⟩ := coupled_relation s hs t c 0 0 p q h
  have hlow : C c*(X+C t)+∑ b, C (p b)*dd t (b.val+3)=0 := by
    simpa [equation,low,hq] using h
  have hp : p=0 := by
    apply triangular_zero (fun b : Fin (s-1) => b.val+2)
      (fun i j h => Fin.ext (by dsimp at h; omega)) p (fun b => dd t (b.val+3))
      (C c*(X+C t))
    · intro b
      simp [dd_coeff]
    · intro b k hk
      simp [dd_coeff,show ¬k<b.val+3 by omega]
    · intro b
      simp [coeff_C_mul,coeff_add,coeff_X]
    · exact hlow
  have H := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  exact ⟨hp,hq,by simpa [hp,coeff_C_mul,coeff_add] using H⟩


end ResearchVerification.Friedland.OddBorderPolynomial

end

-- ResearchVerification.Friedland.OddBorderRadial
section



/-! Actual radial evaluations at the extra points give exactly the
divided-difference polynomial of the odd border construction. No generic
rank hypothesis or independent replacement of the shared factors. -/

namespace ResearchVerification.Friedland.OddBorderRadial

open scoped BigOperators
open BorderNormalForm
open OddBorderPolynomial

abbrev Old (s : ℕ) (D : Type) := Fin (s-1) ⊕ Option D

def yt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(s+1+b.val)
  | .inr none => t^3
  | .inr (some _) => 0

def zt {s : ℕ} {D : Type} (t : ℂ) : Old s D → ℂ
  | .inl b => t^(b.val+3)
  | .inr none => t
  | .inr (some _) => 0

variable {D : Type} [Fintype D]

theorem zdiff (s : ℕ) (t x : ℂ) (p : Old s D → ℂ) :
    (∑ b, p b*(zt x b-zt t b)) =
      (x-t)*((∑ b : Fin (s-1), p (.inl b)*(dd t (b.val+3)).eval x)+p (.inr none)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,zt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = p (.inl b)*((x-t)*(dd t (b.val+3)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · ring

theorem ydiff (s : ℕ) (t x : ℂ) (q : Old s D → ℂ) :
    (∑ b, q b*(yt x b-yt t b)) =
      (x-t)*((∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x)+
        q (.inr none)*(dd t 3).eval x) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_option,yt,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      _ = q (.inl b)*((x-t)*(dd t (s+1+b.val)).eval x) := by rw [dd_eval]
      _ = _ := by ring
  · calc
      _ = q (.inr none)*((x-t)*(dd t 3).eval x) := by rw [dd_eval]
      _ = _ := by ring

/-- The exact evaluation identity, including the squared difference
factor, holds for every scalar node x and every normal-form slice. -/
theorem radial_identity (s : ℕ) (t x c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k) :
    BorderNormalForm.eval F (point x (yt x)) (point (x^2) (zt x)) =
      (x-t)^2*(equation s t c (p (.inr none)) (q (.inr none))
        (fun b => p (.inl b)) (fun b => q (.inl b))).eval x := by
  rw [evaluate_normal F t (t^2) (yt t) (zt t) p q c hform,
    zdiff s t x p,ydiff s t x q]
  simp only [equation,low,shifted,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_finsetSum]
  have H : (∑ b : Fin (s-1), q (.inl b)*((x+t)*(dd t (s+1+b.val)).eval x)) =
      (x+t)*(∑ b : Fin (s-1), q (.inl b)*(dd t (s+1+b.val)).eval x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [H]
  ring

/-- At the other 2s distinct heads the actual radial equations force
the entire polynomial to vanish. The own-head equations are not used
as if they were independent extra equations. -/
theorem radial_polynomial_zero (s : ℕ) (hs : 3 ≤ s)
    (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (nodes : Fin (2*s) → ℂ) (hinj : Function.Injective nodes)
    (hne : ∀ i, nodes i≠t)
    (hrad : ∀ i, BorderNormalForm.eval F (point (nodes i) (yt (nodes i)))
      (point ((nodes i)^2) (zt (nodes i)))=0) :
    equation s t c (p (.inr none)) (q (.inr none))
      (fun b => p (.inl b)) (fun b => q (.inl b))=0 := by
  apply equation_zero_of_roots s hs _ _ _ _ _ _ nodes hinj
  intro i
  have H := hrad i
  rw [radial_identity s t (nodes i) c p q F hform] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (hne i)))


end ResearchVerification.Friedland.OddBorderRadial

end

-- ResearchVerification.Friedland.OddBorderFreeCoordinates
section


/-! Odd-border free-coordinate elimination. Adjacent pairs use two
distinct linear evaluations at each coordinate pair. The coupled
coordinate on four slices uses the exact four-moment equations
at positive distinct slopes, with no numerical determinant assumption. -/

namespace ResearchVerification.Friedland.OddBorderFreeCoordinates

open scoped BigOperators
open EvenBorderConormal

theorem two_evaluations_zero (u v x y : ℂ) (hne : u≠v)
    (h₀ : x+u*y=0) (h₁ : x+v*y=0) : x=0 ∧ y=0 := by
  have h : (u-v)*y=0 := by linear_combination h₀-h₁
  have hy := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hy] using h₀,hy⟩

/-- For each cyclic edge, both endpoint evaluations are separated by
their distinct head slopes. Each vertex receives its own and its
predecessor's evaluation, so the entire two-coordinate family vanishes. -/
theorem cycle_pair_zero {I : Type*} (next : I ≃ I)
    (hne : ∀ i, next i≠i) (t theta : I → ℂ)
    (ht : Function.Injective t) (hθ : Function.Injective theta)
    (x y : I → ℂ)
    (h₀ : ∀ i, (x i+theta i*y i)+(x (next i)+theta i*y (next i))=0)
    (h₁ : ∀ i, t i*(x i+theta i*y i)+
      t (next i)*(x (next i)+theta i*y (next i))=0) :
    x=0 ∧ y=0 := by
  have each (i : I) :
      x i+theta i*y i=0 ∧ x (next i)+theta i*y (next i)=0 :=
    paired_zero _ _ _ _ (fun h => hne i (ht h.symm)) (h₀ i) (h₁ i)
  have hall (i : I) : x i=0 ∧ y i=0 := by
    have H := (each (next.symm i)).2
    rw [next.apply_symm_apply] at H
    have hd : theta i≠theta (next.symm i) := by
      intro he
      have h := congrArg next (hθ he)
      rw [next.apply_symm_apply] at h
      exact hne i h
    exact two_evaluations_zero _ _ _ _ hd (each i).1 H
  exact ⟨funext fun i => (hall i).1,funext fun i => (hall i).2⟩

/-- A polynomial of degree four with missing linear coefficient
isolates one node from three other positive nodes. Its explicit
expression avoids any determinant or genericity assertion. -/
theorem isolate_moment (t u v w : ℝ) (ht : 0<t) (hu : 0<u)
    (hv : 0<v) (hw : 0<w) (htu : t≠u) (htv : t≠v) (htw : t≠w)
    (x y z q : ℂ)
    (h0 : x+y+z+q=0)
    (h2 : (t:ℂ)^2*x+(u:ℂ)^2*y+(v:ℂ)^2*z+(w:ℂ)^2*q=0)
    (h3 : (t:ℂ)^3*x+(u:ℂ)^3*y+(v:ℂ)^3*z+(w:ℂ)^3*q=0)
    (h4 : (t:ℂ)^4*x+(u:ℂ)^4*y+(v:ℂ)^4*z+(w:ℂ)^4*q=0) : x=0 := by
  let A : ℂ := (u:ℂ)+(v:ℂ)+(w:ℂ)
  let B : ℂ := (u:ℂ)*(v:ℂ)+(u:ℂ)*(w:ℂ)+(v:ℂ)*(w:ℂ)
  let D : ℂ := (u:ℂ)*(v:ℂ)*(w:ℂ)
  let P (s : ℂ) := (s-(u:ℂ))*(s-(v:ℂ))*(s-(w:ℂ))*(B*s+D)
  have hpoly (s : ℂ) : P s=B*s^4+(D-B*A)*s^3+(B^2-D*A)*s^2-D^2 := by
    dsimp [P,A,B,D]
    ring
  have hpU : P u=0 := by simp [P]
  have hpV : P v=0 := by simp [P]
  have hpW : P w=0 := by simp [P]
  have hsum : x*P t+y*P u+z*P v+q*P w=0 := by
    rw [hpoly,hpoly,hpoly,hpoly]
    linear_combination B*h4+(D-B*A)*h3+(B^2-D*A)*h2-D^2*h0
  rw [hpU,hpV,hpW,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hsum
  have htu' : (t:ℂ)-(u:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htu
  have htv' : (t:ℂ)-(v:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htv
  have htw' : (t:ℂ)-(w:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htw
  have hpos : 0<(u*v+u*w+v*w)*t+u*v*w := by positivity
  have hlast : B*(t:ℂ)+D≠0 := by
    dsimp [B,D]
    exact_mod_cast (ne_of_gt hpos)
  have hp : P t≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htu' htv') htw') hlast
  exact (mul_eq_zero.mp hsum).resolve_right hp

/-- The four moment equations at positive distinct nodes have
zero kernel, for complex coefficients. -/
theorem four_moments_zero (t : Fin 4 → ℝ) (f : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (h0 : ∑ i, f i=0)
    (h2 : ∑ i, ((t i:ℂ)^2)*f i=0)
    (h3 : ∑ i, ((t i:ℂ)^3)*f i=0)
    (h4 : ∑ i, ((t i:ℂ)^4)*f i=0) : f=0 := by
  have hn (i j : Fin 4) (h : i≠j) : t i≠t j := fun he => h (hinj he)
  simp only [Fin.sum_univ_four] at h0 h2 h3 h4
  funext i
  fin_cases i
  · exact isolate_moment _ _ _ _ (hpos 0) (hpos 1) (hpos 2) (hpos 3)
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide))
      _ _ _ _ h0 h2 h3 h4
  · apply isolate_moment (t 1) (t 0) (t 2) (t 3)
      (hpos 1) (hpos 0) (hpos 2) (hpos 3)
      (hn 1 0 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide))
      (f 1) (f 0) (f 2) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 2) (t 0) (t 1) (t 3)
      (hpos 2) (hpos 0) (hpos 1) (hpos 3)
      (hn 2 0 (by decide)) (hn 2 1 (by decide)) (hn 2 3 (by decide))
      (f 2) (f 0) (f 1) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 3) (t 0) (t 1) (t 2)
      (hpos 3) (hpos 0) (hpos 1) (hpos 2)
      (hn 3 0 (by decide)) (hn 3 1 (by decide)) (hn 3 2 (by decide))
      (f 3) (f 0) (f 1) (f 2)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4

/-- The actual coupled coordinate has p_i=t_i^3 q_i. One old
point on four slices therefore provides exactly the four moments. -/
theorem four_coupled_zero (t : Fin 4 → ℝ) (p q : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (hrel : ∀ i, p i=(t i:ℂ)^3*q i)
    (hp0 : ∑ i, p i=0) (hp1 : ∑ i, (t i:ℂ)*p i=0)
    (hq0 : ∑ i, q i=0) (hq2 : ∑ i, (t i:ℂ)^2*q i=0) :
    p=0 ∧ q=0 := by
  have h3 : ∑ i, (t i:ℂ)^3*q i=0 := by simpa only [← hrel] using hp0
  have h4 : ∑ i, (t i:ℂ)^4*q i=0 := by
    rw [show (∑ i, (t i:ℂ)^4*q i)=∑ i, (t i:ℂ)*p i from by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrel]
      ring]
    exact hp1
  have hq := four_moments_zero t q hpos hinj hq0 hq2 h3 h4
  exact ⟨funext fun i => by rw [hrel,hq]; simp,hq⟩


end ResearchVerification.Friedland.OddBorderFreeCoordinates

end

-- ResearchVerification.Friedland.OddBorderConormal
section



/-! Separate the exact odd-border normal-form argument from the
combinatorial choice of the old points. The old-point detector below
must use actual shared factor triples, not an independent arbitrary
linear map. -/

namespace ResearchVerification.Friedland.OddBorderConormal

open BorderNormalForm OddBorderRadial OddBorderPolynomial
open scoped BigOperators

variable {I D R : Type} [Fintype I] [Fintype D]

/-- The four actual old-point constraints on the free covectors.
The distinguished coordinate is none, with p=t^3*q there. -/
def FreeDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Option D → ℂ) : Prop :=
  ∀ p q : I → Option D → ℂ,
    (∀ i, p i none=t i^3*q i none) →
    (∀ r, (∑ i, X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, t i*X r i*(∑ d, p i d*Z r d))=0) →
    (∀ r, (∑ i, X r i*(∑ d, q i d*Y r d))=0) →
    (∀ r, (∑ i, t i^2*X r i*(∑ d, q i d*Y r d))=0) →
    p=0 ∧ q=0

def padFree {s : ℕ} (v : Option D → ℂ) : Old s D → ℂ
  | .inl _ => 0
  | .inr d => v d

def padOld {s : ℕ} (v : Option D → ℂ) : Axis (Old s D) → ℂ
  | .inl _ => 0
  | .inr j => padFree v j

/-- Evaluate a normal-form slice against a head basis vector and
an actual old-point long factor. -/
theorem left_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ k, F (.inl h) k*padOld v k)=
      head (B:=Old s D) t (.inl h)*(∑ d : Option D,p (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp [head,tail,mul_assoc]

theorem right_eval (s : ℕ) (t c : ℂ) (p q : Old s D → ℂ)
    (F : Axis (Old s D) → Axis (Old s D) → ℂ)
    (hform : ∀ j k, F j k = head t j*tail (zt t) p k+
      tail (yt t) q j*head (t^2) k+c*head t j*head (t^2) k)
    (h : Fin 2) (v : Option D → ℂ) :
    (∑ j, F j (.inl h)*padOld v j)=
      head (B:=Old s D) (t^2) (.inl h)*(∑ d : Option D,q (.inr d)*v d) := by
  simp only [Fintype.sum_sum_type,padOld,padFree,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hform]
  simp only [head,tail,zero_mul,add_zero,zero_add,mul_zero]
  ring

/-- A single actual free detector, the literal extra-point equations,
and the normal form eliminate the entire odd border conormal. -/
theorem odd_conormal (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X : R → I → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : FreeDetector t X Y Z)
    (F : I → Axis (Old s D) → Axis (Old s D) → ℂ)
    (hOld : ∀ i j k, F i (.inr j) (.inr k)=0)
    (hL : ∀ i j, leftArm (F i) (point ((t i)^2) (zt (t i))) j=0)
    (hR : ∀ i k, rightArm (F i) (point (t i) (yt (t i))) k=0)
    (hRad : ∀ i j, BorderNormalForm.eval (F i) (point (t j) (yt (t j)))
      (point ((t j)^2) (zt (t j)))=0)
    (hP : ∀ r h, (∑ i, X r i*(∑ k, F i (.inl h) k*padOld (Z r) k))=0)
    (hQ : ∀ r h, (∑ i, X r i*(∑ j, F i j (.inl h)*padOld (Y r) j))=0) :
    F=0 := by
  choose p q c hform using fun i =>
    normal_form (F i) (t i) ((t i)^2) (yt (t i)) (zt (t i))
      (hOld i) (hL i) (hR i)
  have hpoly (i : I) : equation s (t i) (c i) (p i (.inr none)) (q i (.inr none))
      (fun b => p i (.inl b)) (fun b => q i (.inl b))=0 := by
    let nodes : Fin (2*s) → ℂ := fun j => t (e i j).val
    have hinj : Function.Injective nodes := by
      intro j k he
      apply (e i).injective
      apply Subtype.ext
      exact ht he
    have hne (j : Fin (2*s)) : nodes j≠t i :=
      fun he => (e i j).property (ht he)
    exact radial_polynomial_zero s hs (t i) (c i) (p i) (q i) (F i)
      (hform i) nodes hinj hne (fun j => hRad i (e i j).val)
  let pf : I → Option D → ℂ := fun i d => p i (.inr d)
  let qf : I → Option D → ℂ := fun i d => q i (.inr d)
  have hrel (i : I) : pf i none=t i^3*qf i none :=
    (coupled_relation s hs (t i) (c i) (pf i none) (qf i none)
      (fun b => p i (.inl b)) (fun b => q i (.inl b)) (hpoly i)).2
  have hp (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) (t i) (.inl h)*
        (∑ d, pf i d*Z r d)))=0 := by
    have H := hP r h
    simp_rw [left_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hq (r : R) (h : Fin 2) :
      (∑ i, X r i*(head (B:=Old s D) ((t i)^2) (.inl h)*
        (∑ d, qf i d*Y r d)))=0 := by
    have H := hQ r h
    simp_rw [right_eval s _ _ _ _ _ (hform _)] at H
    exact H
  have hp0 (r : R) : (∑ i, X r i*(∑ d, pf i d*Z r d))=0 := by
    simpa [head] using hp r 1
  have hq0 (r : R) : (∑ i, X r i*(∑ d, qf i d*Y r d))=0 := by
    simpa [head] using hq r 1
  have hp1 (r : R) : (∑ i, t i*X r i*(∑ d, pf i d*Z r d))=0 := by
    have H := hp r 0
    simp only [head,if_true] at H
    have he : (∑ i, X r i*(t i*(∑ d, pf i d*Z r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hq1 (r : R) : (∑ i, t i^2*X r i*(∑ d, qf i d*Y r d))=0 := by
    have H := hq r 0
    simp only [head,if_true] at H
    have he : (∑ i, X r i*(t i^2*(∑ d, qf i d*Y r d)))=0 := by
      simpa using H
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hpz,hqz⟩ := hdet pf qf hrel hp0 hp1 hq0 hq1
  have hfinal (i : I) : p i=0 ∧ q i=0 ∧ c i=0 := by
    have hpF (d : Option D) : p i (.inr d)=0 := congrFun (congrFun hpz i) d
    have hqF (d : Option D) : q i (.inr d)=0 := congrFun (congrFun hqz i) d
    have H := hpoly i
    rw [hpF none,hqF none] at H
    obtain ⟨hpR,hqR,hc⟩ := reserved_zero s hs (t i) (c i) _ _ H
    refine ⟨?_,?_,hc⟩
    · funext d
      cases d with
      | inl b => exact congrFun hpR b
      | inr d => exact hpF d
    · funext d
      cases d with
      | inl b => exact congrFun hqR b
      | inr d => exact hqF d
  funext i j k
  obtain ⟨hp',hq',hc⟩ := hfinal i
  rw [hform,hp',hq',hc]
  cases j <;> cases k <;> simp [tail]


end ResearchVerification.Friedland.OddBorderConormal

end

-- ResearchVerification.Friedland.OddBorderWitness
section



/-! Convert the actual odd conormal detector to the original projected
tangent matrix. Only the free-coordinate point construction remains
as an explicit hypothesis. The extra points are fixed genuine factors. -/

namespace ResearchVerification.Friedland.OddBorderWitness

open GroupedCollisionGlue EvenBorderWitness OddBorderConormal OddBorderRadial
open scoped BigOperators

section Basis

variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]

theorem eval_slice_sum (F : I × J × C → K) (x : I → K) (y : J → K) (z : C → K) :
    eval3 F x y z=∑ i, x i*(∑ j, ∑ k, F (i,j,k)*y j*z k) := by
  unfold eval3
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem eval_second [DecidableEq J] (F : I × J × C → K) (x : I → K)
    (j : J) (z : C → K) :
    eval3 F x (unit j) z=∑ i, x i*(∑ k,F (i,j,k)*z k) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    (∑ l : J, ∑ k : C, F (i,l,k)*unit j l*z k) =
        ∑ l : J, if l=j then ∑ k : C,F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l=j
      · subst l
        simp [unit]
      · simp [unit,hl]
    _ = _ := by simp

theorem eval_third [DecidableEq C] (F : I × J × C → K) (x : I → K)
    (y : J → K) (k : C) :
    eval3 F x y (unit k)=∑ i, x i*(∑ j,F (i,j,k)*y j) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]

end Basis

variable {I D R : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype R]

theorem odd_border (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X₀ : R → I → ℂ) (Y₀ Z₀ : R → Option D → ℂ)
    (hdet : FreeDetector t X₀ Y₀ Z₀) :
    TensorBorderGlue.BorderWitness (A:=I) (B:=Old s D) (H:=Fin 2)
      (R:=R) (S:=I) := by
  classical
  let E : BorderNormalForm.Axis (Old s D) ≃ TensorBorderGlue.Axis (Old s D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt R I → I → ℂ := fun p =>
    match p with
    | .inl r => X₀ r
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Y₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)
  let Z : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Z₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · intro r j
    rfl
  · intro r j
    rfl
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : I → BorderNormalForm.Axis (Old s D) →
        BorderNormalForm.Axis (Old s D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : I) (j k : Old s D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : I) (j : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point ((t i)^2) (zt (t i))) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : I) (k : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (yt (t i))) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (yt (t i)) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : I) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (yt (t j)))
          (BorderNormalForm.point ((t j)^2) (zt (t j)))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (yt (t j)) (E.symm b))
        (fun c => BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old s D), ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (yt (t j)) (E.symm b)*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
          simpa using hs.trans H
    have hp (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ k, F i (.inl h) k*padOld (Z₀ r) k))=0 := by
      have H := hL (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (unit (E (.inl h)))
        (fun k => padOld (Z₀ r) (E.symm k))=0 at H
      rw [eval_second] at H
      calc
        _ = ∑ i, X₀ r i*(∑ k, f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun k => f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k))
        _ = 0 := H
    have hq (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ j, F i j (.inl h)*padOld (Y₀ r) j))=0 := by
      have H := hR (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (fun j => padOld (Y₀ r) (E.symm j))
        (unit (E (.inl h)))=0 at H
      rw [eval_third] at H
      calc
        _ = ∑ i, X₀ r i*(∑ j, f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun j => f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j))
        _ = 0 := H
    have hF := odd_conormal s hs t ht e X₀ Y₀ Z₀ hdet F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H


end ResearchVerification.Friedland.OddBorderWitness

end

-- ResearchVerification.Friedland.OddSquareGrowth
section



/-! Arithmetic and exact reindexing of the odd square growth step.
The only remaining hypothesis is an actual old-point FreeDetector
with no more than the allowed number of points. -/

namespace ResearchVerification.Friedland.OddSquareGrowth

open TensorBorderGlue
open scoped BigOperators Nat

theorem odd_budget (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) :
    (2*s+1)*(2*(m-s)+1) ⌈/⌉ 4 ≤ SquareWidthAnchors.expected (2*s+1) m := by
  apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
  have H := SquareWidthAnchors.expected_border_budget (2*s+1) m (by omega) hm
  have he : 2*m-(2*s+1)+2=2*(m-s)+1 := by omega
  rw [he] at H
  exact H

/-- Exact number of points when the ordinary free coordinates are paired
and the distinguished coordinate is treated in groups of up to four. -/
theorem even_ordinary_budget (s n : ℕ) :
    (2*s+1)*n+(2*s+1) ⌈/⌉ 4 =
      ((2*s+1)*(2*(2*n)+1)) ⌈/⌉ 4 := by
  let a := 2*s+1
  let r := a ⌈/⌉ 4
  have hr : a ≤ 4*r := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  have hprev : 4*(r-1)<a := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr h
    have ha : 0<a := by dsimp [a]; omega
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      omega
    change r≤r-1 at hh
    omega
  change a*n+r = (a*(2*(2*n)+1)) ⌈/⌉ 4
  apply le_antisymm
  · by_contra! h
    have hh : (a*(2*(2*n)+1)) ⌈/⌉ 4 ≤ a*n+r-1 := by omega
    have H := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp hh
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      dsimp [a] at hr
      omega
    rw [show a*n+r-1=a*n+(r-1) by omega] at H
    have he : a*(2*(2*n)+1)=4*(a*n)+a := by ring
    rw [he,Nat.mul_add] at H
    omega
  · apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
    calc
      a*(2*(2*n)+1)=4*(a*n)+a := by ring
      _ ≤ 4*(a*n)+4*r := Nat.add_le_add_left hr _
      _ = 4*(a*n+r) := by ring

/-- The odd-axis width-two step, conditional only on a free detector
with the correct finite old-coordinate and point cardinalities. -/
theorem odd_width_step_of_detector {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R]
    (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hD : Fintype.card D=m-s)
    (hR : Fintype.card R≤SquareWidthAnchors.expected (2*s+1) m)
    (t : Fin (2*s+1) → ℂ) (ht : Function.Injective t)
    (X : R → Fin (2*s+1) → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : OddBorderConormal.FreeDetector t X Y Z)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let A := Fin (2*s+1)
  let B := OddBorderRadial.Old s D
  let r := SquareWidthAnchors.expected (2*s+1) m
  let P := Fin (r-Fintype.card R)
  let R' := R ⊕ P
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,OddBorderRadial.Old,hD]
    omega)
  let er : Fin r ≃ R' := Fintype.equivOfCardEq (by
    simp [R',P]
    omega)
  have e (i : A) : Fin (2*s) ≃ {j : A // j≠i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      simp [A])
  have hborder0 := OddBorderWitness.odd_border s hs t ht e X Y Z hdet
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R') (S:=A) :=
    EvenSquareGrowth.pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R' :=
    GenericSquareGrowth.reindex (Equiv.refl A) eb.symm er.symm
      (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s+1) (m+2)) ≃ Pt R' A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er]
      simp [r,A])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex (Equiv.refl A) eB eR hfull)


end ResearchVerification.Friedland.OddSquareGrowth

end

-- ResearchVerification.Friedland.OddBorderPairAssembly
section


/-! Actual old-point evaluations on a distinguished coordinate and
disjoint ordinary coordinate pairs. These lemmas provide an independent
composition interface for the full odd-width border construction. -/

namespace ResearchVerification.Friedland.OddBorderPairAssembly

open scoped BigOperators
open OddBorderConormal OddBorderFreeCoordinates

variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def pairX (next : I ≃ I) (i : I) (j : I) : ℂ :=
  (if j=i then 1 else 0)+(if j=next i then 1 else 0)

def pairY (theta : I → ℂ) (r : I × D) : Option (D × Fin 2) → ℂ
  | none => 0
  | some (d,k) => if d=r.2 then if k=0 then 1 else theta r.1 else 0

omit [Fintype I] [DecidableEq I] in
/-- Evaluating the actual two-coordinate supported vector. -/
theorem pair_eval (theta : I → ℂ) (r : I × D)
    (p : Option (D × Fin 2) → ℂ) :
    (∑ d, p d*pairY theta r d)=
      p (some (r.2,0))+theta r.1*p (some (r.2,1)) := by
  simp only [Fintype.sum_option,pairY,mul_zero,zero_add,Fintype.sum_prod_type]
  calc
    _ = ∑ d : D, if d=r.2 then
        p (some (d,0))+p (some (d,1))*theta r.1 else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d=r.2 <;> simp [hd,Fin.sum_univ_two]
    _ = _ := by simp [mul_comm]

theorem pair_first_eval (next : I ≃ I) (i : I) (f : I → ℂ) :
    (∑ j, pairX next i j*f j)=f i+f (next i) := by
  simp [pairX,add_mul,Finset.sum_add_distrib,ite_mul]

/-- The actual cyclic old points eliminate every ordinary covector
pair simultaneously, with any two injective head-slope functions. -/
theorem ordinary_pairs_zero (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t) (hθ : Function.Injective theta)
    (p : I → Option (D × Fin 2) → ℂ)
    (h0 : ∀ r : I × D, (∑ i, pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0)
    (h1 : ∀ r : I × D, (∑ i, t i*pairX next r.1 i*(∑ d,p i d*pairY theta r d))=0) :
    ∀ i d k, p i (some (d,k))=0 := by
  intro i d k
  let x : I → ℂ := fun j => p j (some (d,0))
  let y : I → ℂ := fun j => p j (some (d,1))
  have H0 (j : I) : (x j+theta j*y j)+(x (next j)+theta j*y (next j))=0 := by
    have H := h0 (j,d)
    simp_rw [pair_eval] at H
    rw [pair_first_eval] at H
    exact H
  have H1 (j : I) : t j*(x j+theta j*y j)+
      t (next j)*(x (next j)+theta j*y (next j))=0 := by
    have H := h1 (j,d)
    simp_rw [pair_eval] at H
    have he : (∑ i, t i*pairX next j i*(p i (some (d,0))+theta j*p i (some (d,1))))=
        ∑ i, pairX next j i*(t i*(p i (some (d,0))+theta j*p i (some (d,1)))) := by
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [he,pair_first_eval] at H
    exact H
  obtain ⟨hx,hy⟩ := cycle_pair_zero next hne t theta ht hθ x y H0 H1
  fin_cases k
  · exact congrFun hx i
  · exact congrFun hy i

def coupledPad (v : ℂ) : Option (D × Fin 2) → ℂ
  | none => v
  | some _ => 0

omit [DecidableEq D] in
/-- The distinguished-coordinate old points do not see any ordinary
coordinate. This statement is an exact finite sum identity. -/
theorem coupled_eval (p : Option (D × Fin 2) → ℂ) (v : ℂ) :
    (∑ d,p d*coupledPad v d)=p none*v := by
  simp [Fintype.sum_option,coupledPad]

/-- Compose ordinary cyclic pairs with any actual detector of the
coupled coordinate. No assumption about generic local ranks is made. -/
theorem assemble (next : I ≃ I) (hne : ∀ i, next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (W : R → I → ℂ)
    (hstar : ∀ p q : I → ℂ, (∀ i,p i=t i^3*q i) →
      (∀ r, (∑ i,W r i*p i)=0) →
      (∀ r, (∑ i,t i*W r i*p i)=0) →
      (∀ r, (∑ i,W r i*q i)=0) →
      (∀ r, (∑ i,t i^2*W r i*q i)=0) → p=0 ∧ q=0) :
    FreeDetector (D:=D × Fin 2) t
      (fun r : (I × D) ⊕ R => r.elim (fun p => pairX next p.1) W)
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1))
      (fun r : (I × D) ⊕ R => r.elim (pairY theta) (fun _ => coupledPad 1)) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ p
    (fun r => hp0 (.inl r)) (fun r => hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ q
    (fun r => hq0 (.inl r)) (fun r => hq1 (.inl r))
  obtain ⟨hp',hq'⟩ := hstar (fun i => p i none) (fun i => q i none) hrel
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,coupled_eval,mul_one] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d => exact hp i d.1 d.2
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d => exact hq i d.1 d.2


end ResearchVerification.Friedland.OddBorderPairAssembly

end

-- ResearchVerification.Friedland.OddBorderCoupledAssembly
section


/-! A uniform detector of the distinguished coordinate by groups
of at most four slices. Missing slice slots are padded with zero
covectors, not with extra rank-one points. -/

namespace ResearchVerification.Friedland.OddBorderCoupledAssembly

open scoped BigOperators
open OddBorderFreeCoordinates

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def groupX (e : I → G × Fin 4) (g : G) (i : I) : ℂ :=
  if (e i).1=g then 1 else 0

def push (e : I → G × Fin 4) (f : I → ℂ) (g : G) (k : Fin 4) : ℂ :=
  ∑ i, if e i=(g,k) then f i else 0

omit [DecidableEq I] [Fintype G] in
theorem moment_push (e : I → G × Fin 4) (f : I → ℂ)
    (g : G) (w : Fin 4 → ℂ) :
    (∑ k, w k*push e f g k)=
      ∑ i, groupX e g i*(w (e i).2*f i) := by
  simp only [push,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg : (e i).1=g
  · have H (k : Fin 4) : (e i)=(g,k) ↔ (e i).2=k := by
      constructor
      · exact fun h => congrArg Prod.snd h
      · intro h
        exact Prod.ext hg h
    simp [H,groupX,hg,mul_ite]
  · have H (k : Fin 4) : e i≠(g,k) := fun h => hg (congrArg Prod.fst h)
    simp [H,groupX,hg]

omit [Fintype G] in
theorem push_eq (e : I → G × Fin 4) (he : Function.Injective e)
    (f : I → ℂ) (i : I) : push e f (e i).1 (e i).2=f i := by
  simp [push,Prod.mk.eta,he.eq_iff]

omit [Fintype G] in
/-- The actual old points supported on at most four slices and the
single distinguished long coordinate eliminate both coupled covectors. -/
theorem grouped_star_zero (e : I → G × Fin 4) (he : Function.Injective e)
    (T : G → Fin 4 → ℝ) (hpos : ∀ g k, 0<T g k)
    (hinj : ∀ g, Function.Injective (T g))
    (p q : I → ℂ)
    (hrel : ∀ i, p i=((T (e i).1 (e i).2:ℂ)^3)*q i)
    (h0 : ∀ g, (∑ i,groupX e g i*p i)=0)
    (h1 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i)=0)
    (h2 : ∀ g, (∑ i,groupX e g i*q i)=0)
    (h3 : ∀ g, (∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i)=0) :
    p=0 ∧ q=0 := by
  have hpush (g : G) : push e q g=0 := by
    apply four_moments_zero (T g) (push e q g) (hpos g) (hinj g)
    · have H := moment_push e q g (fun _ => 1)
      simp only [one_mul] at H
      exact H.trans (h2 g)
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)^2*groupX e g i*q i := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h3 g
    · rw [moment_push]
      calc
        _ = ∑ i,groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g <;> simp [groupX,hh]
        _ = 0 := h0 g
    · rw [moment_push]
      calc
        _ = ∑ i,(T (e i).1 (e i).2:ℂ)*groupX e g i*p i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrel]
          by_cases hh : (e i).1=g
          · simp only [groupX,hh,if_true,mul_one,one_mul]
            ring
          · simp [groupX,hh]
        _ = 0 := h1 g
  have hq : q=0 := by
    funext i
    rw [← push_eq e he q i,hpush]
    rfl
  refine ⟨?_,hq⟩
  funext i
  rw [hrel,hq]
  simp


end ResearchVerification.Friedland.OddBorderCoupledAssembly

end

-- ResearchVerification.Friedland.OddEvenOrdinaryGrowth
section



/-! The odd first-axis width step with an even number of ordinary
old coordinates, using the exact old point count and one actual
coupled-coordinate point per group of at most four slices. -/

namespace ResearchVerification.Friedland.OddEvenOrdinaryGrowth

open scoped BigOperators Nat
open OddBorderCoupledAssembly OddBorderPairAssembly

theorem width_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let g := a ⌈/⌉ 4
  let I := Fin a
  let G := Fin g
  let D := Fin n
  have ha : 1<a := by dsimp [a]; omega
  have hcap : a≤4*g :=
    (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i≠i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha
    rw [h1] at H
    simp at H
  let e : I → G × Fin 4 := fun i =>
    (⟨i.val/4,by have hi := i.isLt; omega⟩,⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  have he : Function.Injective e := by
    intro i j h
    have h1 := congrArg (fun q : G × Fin 4 => q.1.val) h
    have h2 := congrArg (fun q : G × Fin 4 => q.2.val) h
    change i.val/4=j.val/4 at h1
    change i.val%4=j.val%4 at h2
    apply Fin.ext
    omega
  let t : I → ℂ := fun i => ((i.val+1:ℕ):ℂ)
  let T : G → Fin 4 → ℝ := fun k j => ((4*k.val+j.val+1:ℕ):ℝ)
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    have H : i.val+1=j.val+1 := by
      dsimp [t] at h
      exact_mod_cast h
    omega
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    have H : (i.val+1)^2=(j.val+1)^2 := by
      dsimp [t] at h
      exact_mod_cast h
    apply Fin.ext
    by_contra hh
    rcases lt_or_gt_of_ne hh with hlt|hlt
    · have hlt' : (i.val+1)^2<(j.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · have hlt' : (j.val+1)^2<(i.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
  have hTpos (k : G) (j : Fin 4) : 0<T k j := by
    dsimp [T]
    positivity
  have hTinj (k : G) : Function.Injective (T k) := by
    intro i j h
    apply Fin.ext
    have H : 4*k.val+i.val+1=4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    omega
  have htT (i : I) : (T (e i).1 (e i).2:ℂ)=t i := by
    dsimp [T,e,t]
    have H : 4*(i.val/4)+i.val%4+1=i.val+1 := by omega
    exact_mod_cast H
  let W : G → I → ℂ := groupX e
  have hstar (p q : I → ℂ) (hrel : ∀ i,p i=t i^3*q i)
      (h0 : ∀ k, (∑ i,W k i*p i)=0)
      (h1 : ∀ k, (∑ i,t i*W k i*p i)=0)
      (h2 : ∀ k, (∑ i,W k i*q i)=0)
      (h3 : ∀ k, (∑ i,t i^2*W k i*q i)=0) : p=0 ∧ q=0 := by
    apply grouped_star_zero e he T hTpos hTinj p q
    · simpa only [htT] using hrel
    · exact h0
    · simpa only [htT] using h1
    · exact h2
    · simpa only [htT] using h3
  have hdet := assemble (D:=D) next hnext t t ht ht2 ht W hstar
  let R := (I × D) ⊕ G
  have hR : Fintype.card R≤SquareWidthAnchors.expected a m := by
    have H := OddSquareGrowth.odd_budget s m hs hm
    rw [hn] at H
    have H' := OddSquareGrowth.even_ordinary_budget s n
    change a*n+g=(a*(2*(2*n)+1)) ⌈/⌉ 4 at H'
    rw [← H'] at H
    simpa [R,I,D,G] using H
  have hD : Fintype.card (D × Fin 2)=m-s := by simp [D,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hR t ht
    _ _ _ hdet hr hb


end ResearchVerification.Friedland.OddEvenOrdinaryGrowth

end

-- ResearchVerification.Friedland.FiveSliceBorderGadget
section


/-! The fixed five-slice border gadget from the odd width-two border
proof (Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md,
section 2.3). Scale the five coupled-coordinate columns by t_i^3
to remove their rational denominators. An exact modular left inverse
certifies injectivity of this actual 16 by 15 system over C. -/

namespace ResearchVerification.Friedland.FiveSliceBorderGadget

def xs : Fin 4 → Fin 5 → ℤ :=
  ![![47,51,76,95,3], ![14,83,95,25,31], ![87,42,27,83,25], ![41,65,55,8,2]]
def ys : Fin 4 → Fin 2 → ℤ :=
  ![![87,76], ![84,54], ![82,33], ![45,79]]
def zs : Fin 4 → Fin 2 → ℤ :=
  ![![12,30], ![12,45], ![98,13], ![38,40]]

def slope (i : Fin 5) : ℤ := i.val+1

/-- First five columns are the coupled variables after scaling; the
next five and last five are the independent old covectors. -/
def gadget : Matrix (Fin 16) (Fin 15) ℤ := fun r c =>
  let j : Fin 4 := ⟨r.val/4,by omega⟩
  let i : Fin 5 := ⟨c.val%5,by omega⟩
  let t := slope i
  let x := xs j i
  let k := c.val/5
  match r.val%4 with
  | 0 => if k=0 then x*zs j 0*t^3 else if k=1 then x*zs j 1 else 0
  | 1 => if k=0 then x*zs j 0*t^4 else if k=1 then x*zs j 1*t else 0
  | 2 => if k=0 then x*ys j 0 else if k=2 then x*ys j 1 else 0
  | _ => if k=0 then x*ys j 0*t^2 else if k=2 then x*ys j 1*t^2 else 0

def leftInverseData : Array ℤ := #[
  0, 16, 100, 99, 100, 53, 9, 34, 38, 34, 58, 46, 57, 2, 64, 22,
  0, 19, 1, 37, 94, 20, 43, 81, 71, 53, 1, 85, 98, 75, 38, 53,
  0, 19, 50, 65, 89, 58, 67, 14, 90, 53, 1, 11, 60, 81, 91, 60,
  0, 15, 98, 54, 68, 80, 44, 25, 35, 95, 1, 74, 61, 5, 35, 7,
  0, 51, 92, 49, 38, 92, 67, 23, 29, 20, 57, 18, 44, 63, 13, 70,
  0, 39, 18, 70, 98, 54, 87, 57, 47, 14, 13, 16, 77, 76, 29, 80,
  0, 35, 54, 64, 27, 21, 43, 40, 92, 83, 50, 58, 95, 20, 36, 87,
  0, 65, 84, 4, 25, 50, 80, 99, 96, 25, 60, 35, 27, 10, 69, 10,
  0, 52, 45, 28, 100, 50, 69, 52, 47, 16, 81, 88, 9, 16, 12, 40,
  0, 72, 10, 79, 99, 62, 91, 54, 2, 96, 57, 44, 81, 25, 68, 77,
  0, 83, 17, 0, 76, 96, 65, 54, 54, 88, 60, 59, 58, 19, 56, 65,
  0, 65, 50, 86, 23, 21, 34, 60, 73, 75, 10, 38, 85, 11, 46, 57,
  0, 4, 50, 56, 69, 98, 76, 15, 14, 59, 85, 77, 81, 79, 98, 47,
  0, 99, 56, 8, 77, 53, 32, 10, 44, 21, 35, 78, 9, 59, 35, 67,
  0, 7, 25, 31, 0, 59, 71, 13, 44, 78, 84, 55, 27, 66, 40, 69
]

def leftInverse : Matrix (Fin 15) (Fin 16) ℤ :=
  fun i j => leftInverseData[i.val*16+j.val]?.getD 0

def quotientData : Array ℤ := #[
  24806, 108748, 331392, 1219188, 862471, 2942, 10246, 13905, 7346, 5835, 13074, 36518, 88108, 151908, 30878,
  24151, 169386, 516255, 1794527, 1256928, 5174, 12872, 15640, 8367, 4220, 7635, 39394, 87225, 102741, 55864,
  23802, 158577, 513940, 1857388, 1320983, 5073, 14931, 19884, 10163, 6830, 9857, 34801, 74145, 93185, 15436,
  25344, 142373, 450156, 2440035, 1832054, 3660, 11930, 16820, 10705, 8240, 9371, 25719, 57161, 107759, 29805,
  19858, 114725, 403227, 951390, 697374, 3809, 14504, 22129, 12381, 7805, 10454, 34775, 73992, 84881, 20513,
  17259, 136855, 452745, 913348, 629606, 4660, 15100, 20599, 10207, 5995, 8510, 44215, 101140, 110189, 35599,
  32441, 167730, 486525, 2514742, 1687806, 4615, 8482, 10741, 10271, 3765, 11809, 44298, 96777, 121648, 36732,
  25073, 120185, 350367, 1343028, 904054, 3331, 8591, 13645, 12149, 4860, 9686, 33247, 66330, 51068, 50899,
  23495, 100361, 303390, 955203, 650601, 2773, 10454, 15675, 10628, 5545, 9959, 33004, 67965, 91745, 44587,
  25652, 167798, 553173, 2478428, 1752769, 4828, 14849, 21345, 16689, 7684, 11754, 48448, 107274, 132609, 40933,
  26614, 162345, 534135, 2537969, 1855937, 5072, 16140, 24638, 19254, 9760, 8755, 33250, 61748, 47718, 38659,
  26283, 154748, 471177, 2337950, 1511026, 4398, 8333, 11648, 12922, 3610, 10181, 43433, 103431, 137978, 40534,
  28373, 154196, 509085, 1639984, 1297274, 4513, 16787, 23226, 9515, 9110, 13685, 36484, 71676, 112883, 29158,
  20230, 106363, 373746, 1157386, 709644, 4025, 13501, 21117, 16537, 5885, 9061, 26739, 47465, 57440, 24141,
  26925, 140853, 445059, 2073521, 1530384, 3342, 9750, 13833, 8144, 5785, 10056, 31414, 60478, 74274, 23048
]

def quotientMatrix : Matrix (Fin 15) (Fin 15) ℤ :=
  fun i j => quotientData[i.val*15+j.val]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_integer_product (i j : Fin 15) :
    (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
  have h : ∀ i j : Fin 15,
      (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
    decide +kernel
  exact h i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_left_inverse_mod :
    leftInverse.map (Int.castRingHom (ZMod 101)) *
      gadget.map (Int.castRingHom (ZMod 101)) = 1 := by
  rw [← Matrix.map_mul]
  ext i j
  rw [Matrix.map_apply,exact_integer_product,map_add,map_mul]
  have hz : (Int.castRingHom (ZMod 101)) (101 : ℤ)=0 := by decide
  rw [hz,zero_mul,add_zero]
  by_cases h : i=j <;> simp [h,Matrix.one_apply]

set_option maxRecDepth 4096 in
theorem transpose_surjective :
    Function.Surjective (gadget.map (Int.castRingHom ℂ)).transpose.mulVec := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have h : gadget.transpose.map (Int.castRingHom (ZMod 101)) *
      leftInverse.transpose.map (Int.castRingHom (ZMod 101)) = 1 := by
    change (gadget.map (Int.castRingHom (ZMod 101))).transpose *
      (leftInverse.map (Int.castRingHom (ZMod 101))).transpose = 1
    have H := congrArg Matrix.transpose exact_left_inverse_mod
    rw [Matrix.transpose_mul,Matrix.transpose_one] at H
    exact H
  exact GroupedCollisionGlue.modular_right_inverse_lift 101 gadget.transpose leftInverse.transpose h

theorem injective : Function.Injective (gadget.map (Int.castRingHom ℂ)).mulVec := by
  let M := gadget.map (Int.castRingHom ℂ)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp transpose_surjective
  have hL : A.transpose*M=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose hA
  intro f g h
  change M.mulVec f=M.mulVec g at h
  have H := congrArg A.transpose.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL] at H
  simpa using H


end ResearchVerification.Friedland.FiveSliceBorderGadget

end

-- ResearchVerification.Friedland.OddBorderFive
section



/-! Connect the fixed finite-field certificate to the four actual
old-point equations on five slices and two remaining old coordinates.
The coupled p coefficient is t^3 times q; the certificate variables
are q at the coupled coordinate, p at the free coordinate, q at the
free coordinate. -/

namespace ResearchVerification.Friedland.OddBorderFive

open FiveSliceBorderGadget
open scoped BigOperators

def X (j : Fin 4) (i : Fin 5) : ℂ := (xs j i : ℂ)
def Y (j : Fin 4) (k : Fin 2) : ℂ := (ys j k : ℂ)
def Z (j : Fin 4) (k : Fin 2) : ℂ := (zs j k : ℂ)
def T (i : Fin 5) : ℂ := (slope i : ℂ)

def rowEntry (j h : Fin 4) (k : Fin 3) (i : Fin 5) : ℂ :=
  ![![X j i*Z j 0*T i^3, X j i*Z j 1, 0],
    ![X j i*Z j 0*T i^4, X j i*Z j 1*T i, 0],
    ![X j i*Y j 0, 0, X j i*Y j 1],
    ![X j i*Y j 0*T i^2, 0, X j i*Y j 1*T i^2]] h k

/-- This finite identity checks every entry of the matrix with the
actual row/column numbering used in the modular certificate. -/
theorem entry_eq (j h : Fin 4) (k : Fin 3) (i : Fin 5) :
    (gadget.map (Int.castRingHom ℂ)) (finProdFinEquiv (j,h))
      (finProdFinEquiv (k,i)) = rowEntry j h k i := by
  have hj := j.isLt
  have hh := h.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hr₁ : (finProdFinEquiv (j,h)).val/4=j.val := by
    change (h.val+4*j.val)/4=j.val
    omega
  have hr₂ : (finProdFinEquiv (j,h)).val%4=h.val := by
    change (h.val+4*j.val)%4=h.val
    omega
  have hc₁ : (finProdFinEquiv (k,i)).val/5=k.val := by
    change (i.val+5*k.val)/5=k.val
    omega
  have hc₂ : (finProdFinEquiv (k,i)).val%5=i.val := by
    change (i.val+5*k.val)%5=i.val
    omega
  simp only [Matrix.map_apply,gadget,hr₁,hr₂,hc₁,hc₂]
  fin_cases h <;> fin_cases k <;>
    simp [rowEntry,X,Y,Z,T]

/-- The actual four old-point constraints for the five-slice gadget
eliminate every remaining covector, with the same factors in all rows. -/
theorem five_mixed_zero (p q v w : Fin 5 → ℂ)
    (hrel : ∀ i, p i=T i^3*q i)
    (h0 : ∀ j : Fin 4, (∑ i, X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h1 : ∀ j : Fin 4, (∑ i, T i*X j i*(Z j 0*p i+Z j 1*v i))=0)
    (h2 : ∀ j : Fin 4, (∑ i, X j i*(Y j 0*q i+Y j 1*w i))=0)
    (h3 : ∀ j : Fin 4, (∑ i, T i^2*X j i*(Y j 0*q i+Y j 1*w i))=0) :
    p=0 ∧ q=0 ∧ v=0 ∧ w=0 := by
  let f : Fin 3 → Fin 5 → ℂ := ![q,v,w]
  let g : Fin 15 → ℂ := fun c => f ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).1 ((finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).symm c).2
  have hg : (gadget.map (Int.castRingHom ℂ)).mulVec g=0 := by
    funext r
    obtain ⟨⟨j,h⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective r
    unfold Matrix.mulVec dotProduct
    rw [← (finProdFinEquiv : Fin 3 × Fin 5 ≃ Fin 15).sum_comp]
    simp only [entry_eq,g,Equiv.symm_apply_apply,Fintype.sum_prod_type,Fin.sum_univ_three]
    fin_cases h
    · have hh := h0 j
      simp_rw [hrel] at hh
      simp [rowEntry,f,← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · have hh := h1 j
      simp_rw [hrel] at hh
      simp [rowEntry,f,← Finset.sum_add_distrib]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [rowEntry,f,← Finset.sum_add_distrib]
      convert h2 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [rowEntry,f,← Finset.sum_add_distrib]
      convert h3 j using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hg0 : g=0 := injective (by simpa using hg)
  have hf : ∀ k i, f k i=0 := by
    intro k i
    have H := congrFun hg0 (finProdFinEquiv (k,i))
    simpa [g] using H
  have hq : q=0 := funext fun i => hf 0 i
  refine ⟨?_,hq,funext fun i => hf 1 i,funext fun i => hf 2 i⟩
  funext i
  rw [hrel,hq]
  simp


end ResearchVerification.Friedland.OddBorderFive

end

-- ResearchVerification.Friedland.OddBorderMixedAssembly
section



/-! When the ordinary old coordinate count is odd, separate one
uncoupled coordinate. The remaining two-coordinate system is solved
with actual old triples and can be composed with arbitrary cyclic pairs. -/

namespace ResearchVerification.Friedland.OddBorderMixedAssembly

open scoped BigOperators
open OddBorderConormal OddBorderPairAssembly OddBorderFreeCoordinates

variable {I D R : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def MixedDetector (t : I → ℂ) (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ) : Prop :=
  ∀ p q v w : I → ℂ, (∀ i,p i=t i^3*q i) →
    (∀ r, (∑ i,X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,t i*X r i*(Z r 0*p i+Z r 1*v i))=0) →
    (∀ r, (∑ i,X r i*(Y r 0*q i+Y r 1*w i))=0) →
    (∀ r, (∑ i,t i^2*X r i*(Y r 0*q i+Y r 1*w i))=0) →
    p=0 ∧ q=0 ∧ v=0 ∧ w=0

theorem five_detector : MixedDetector OddBorderFive.T
    OddBorderFive.X OddBorderFive.Y OddBorderFive.Z :=
  OddBorderFive.five_mixed_zero

abbrev Ordinary (D : Type) := (D × Fin 2) ⊕ Unit

def liftPair (v : Option (D × Fin 2) → ℂ) : Option (Ordinary D) → ℂ
  | none => 0
  | some (.inl d) => v (some d)
  | some (.inr _) => 0

def liftMixed (v : Fin 2 → ℂ) : Option (Ordinary D) → ℂ
  | none => v 0
  | some (.inl _) => 0
  | some (.inr _) => v 1

def restrictPair (p : Option (Ordinary D) → ℂ) : Option (D × Fin 2) → ℂ
  | none => 0
  | some d => p (some (.inl d))

omit [DecidableEq D] in
theorem eval_liftPair (p : Option (Ordinary D) → ℂ)
    (v : Option (D × Fin 2) → ℂ) :
    (∑ d,p d*liftPair v d)=∑ d,restrictPair p d*v d := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftPair,restrictPair]

omit [DecidableEq D] in
theorem eval_liftMixed (p : Option (Ordinary D) → ℂ) (v : Fin 2 → ℂ) :
    (∑ d,p d*liftMixed v d)=v 0*p none+v 1*p (some (.inr ())) := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,liftMixed,mul_comm]

/-- Combine a genuine two-coordinate detector and any number of cyclic
pairs. The same old-point factors occur in all four equations. -/
theorem mixed_assemble (next : I ≃ I) (hne : ∀ i,next i≠i)
    (t theta : I → ℂ) (ht : Function.Injective t)
    (ht2 : Function.Injective (fun i => t i^2)) (hθ : Function.Injective theta)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (hdet : MixedDetector t X Y Z) :
    FreeDetector (D:=Ordinary D) t
      (fun r : (I × D) ⊕ R => r.elim (fun u => pairX next u.1) X)
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Y r)))
      (fun r : (I × D) ⊕ R => r.elim (fun u => liftPair (pairY theta u)) (fun r => liftMixed (Z r))) := by
  intro p q hrel hp0 hp1 hq0 hq1
  have hp := ordinary_pairs_zero next hne t theta ht hθ
    (fun i => restrictPair (p i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hp1 (.inl r))
  have hq := ordinary_pairs_zero next hne (fun i => t i^2) theta ht2 hθ
    (fun i => restrictPair (q i))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq0 (.inl r))
    (fun r => by simpa only [Sum.elim_inl,eval_liftPair] using hq1 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := hdet
    (fun i => p i none) (fun i => q i none)
    (fun i => p i (some (.inr ()))) (fun i => q i (some (.inr ()))) hrel
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hp1 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq0 (.inr r))
    (fun r => by simpa only [Sum.elim_inr,eval_liftMixed] using hq1 (.inr r))
  constructor
  · funext i d
    cases d with
    | none => exact congrFun hp' i
    | some d =>
      cases d with
      | inl d => exact hp i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hv' i
  · funext i d
    cases d with
    | none => exact congrFun hq' i
    | some d =>
      cases d with
      | inl d => exact hq i d.1 d.2
      | inr d =>
        cases d
        exact congrFun hw' i


end ResearchVerification.Friedland.OddBorderMixedAssembly

end

-- ResearchVerification.Friedland.OddBorderSmallMixed
section



/-! The 3- and 4-slice mixed-coordinate blocks: one old point on the
coupled coordinate, and two old points on the ordinary coordinate.
For 3 slices one ordinary pair is a singleton. -/

namespace ResearchVerification.Friedland.OddBorderSmallMixed

open scoped BigOperators
open OddBorderMixedAssembly OddBorderFreeCoordinates EvenBorderConormal

def mixedX (n : ℕ) (r : Fin 3) (i : Fin n) : ℂ :=
  if r=0 then 1 else if i.val/2=r.val-1 then 1 else 0

def mixedY (r : Fin 3) (j : Fin 2) : ℂ :=
  if r=0 then if j=0 then 1 else 0 else if j=1 then 1 else 0

/-- The ordinary-coordinate block is solved by the two separated
pairs of slice heads. -/
theorem four_detector (t : Fin 4 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 4) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  have H0 := hp0 0
  have H1 := hp1 0
  have H2 := hq0 0
  have H3 := hq1 0
  simp [mixedX,mixedY] at H0 H1 H2 H3
  obtain ⟨hp,hq⟩ := four_coupled_zero t p q hpos hinj hrel H0 H1 H2 H3
  have ht (i j : Fin 4) (hne : i≠j) : (t i:ℂ)≠(t j:ℂ) := by
    intro he
    exact hne (hinj (by exact_mod_cast he))
  have ht2 (i j : Fin 4) (hne : i≠j) : (t i:ℂ)^2≠(t j:ℂ)^2 := by
    intro he
    have H : (t i)^2=(t j)^2 := by exact_mod_cast he
    have hh : (t i-t j)*(t i+t j)=0 := by nlinarith [H]
    have hplus : t i+t j≠0 := by linarith [hpos i,hpos j]
    have h : t i=t j := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hplus)
    exact hne (hinj h)
  have hv01 : v 0=0 ∧ v 1=0 := by
    have H := hp0 1
    have H' := hp1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 0 1 (by decide)) H H'
  have hv23 : v 2=0 ∧ v 3=0 := by
    have H := hp0 2
    have H' := hp1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht 2 3 (by decide)) H H'
  have hw01 : w 0=0 ∧ w 1=0 := by
    have H := hq0 1
    have H' := hq1 1
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 0 1 (by decide)) H H'
  have hw23 : w 2=0 ∧ w 3=0 := by
    have H := hq0 2
    have H' := hq1 2
    simp [mixedX,mixedY,Fin.sum_univ_four] at H H'
    exact paired_zero _ _ _ _ (ht2 2 3 (by decide)) H H'
  refine ⟨hp,hq,?_,?_⟩
  · funext i
    fin_cases i
    · exact hv01.1
    · exact hv01.2
    · exact hv23.1
    · exact hv23.2
  · funext i
    fin_cases i
    · exact hw01.1
    · exact hw01.2
    · exact hw23.1
    · exact hw23.2

/-- Pad a three-slice block by a zero fourth covector. The dummy
slope is larger than every real slope, so the four-moment argument
remains injective. There are still exactly three actual old points. -/
theorem three_detector (t : Fin 3 → ℝ) (hpos : ∀ i,0<t i)
    (hinj : Function.Injective t) :
    MixedDetector (fun i => (t i:ℂ)) (mixedX 3) mixedY mixedY := by
  intro p q v w hrel hp0 hp1 hq0 hq1
  let T : Fin 4 → ℝ := ![t 0,t 1,t 2,t 0+t 1+t 2+1]
  let P : Fin 4 → ℂ := ![p 0,p 1,p 2,0]
  let Q : Fin 4 → ℂ := ![q 0,q 1,q 2,0]
  let V : Fin 4 → ℂ := ![v 0,v 1,v 2,0]
  let W : Fin 4 → ℂ := ![w 0,w 1,w 2,0]
  have ht : ∀ i,0<T i := by
    intro i
    fin_cases i
    · exact hpos 0
    · exact hpos 1
    · exact hpos 2
    · change 0<t 0+t 1+t 2+1
      linarith [hpos 0,hpos 1,hpos 2]
  have htinj : Function.Injective T := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [T] at h ⊢
    all_goals first
      | have H := hinj h; omega
      | linarith [hpos 0,hpos 1,hpos 2]
  have Hrel (i : Fin 4) : P i=(T i:ℂ)^3*Q i := by
    fin_cases i
    · exact hrel 0
    · exact hrel 1
    · exact hrel 2
    · simp [P,Q]
  have H0 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,P,V] using h
  have H1 (r : Fin 3) :
      (∑ i,(T i:ℂ)*mixedX 4 r i*(mixedY r 0*P i+mixedY r 1*V i))=0 := by
    have h := hp1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,P,V] using h
  have H2 (r : Fin 3) :
      (∑ i,mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq0 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,Q,W] using h
  have H3 (r : Fin 3) :
      (∑ i,(T i:ℂ)^2* mixedX 4 r i*(mixedY r 0*Q i+mixedY r 1*W i))=0 := by
    have h := hq1 r
    fin_cases r <;> simpa [mixedX,mixedY,Fin.sum_univ_four,Fin.sum_univ_three,T,Q,W] using h
  obtain ⟨HP,HQ,HV,HW⟩ := four_detector T ht htinj P Q V W Hrel H0 H1 H2 H3
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    fin_cases i
    · exact congrFun HP 0
    · exact congrFun HP 1
    · exact congrFun HP 2
  · funext i
    fin_cases i
    · exact congrFun HQ 0
    · exact congrFun HQ 1
    · exact congrFun HQ 2
  · funext i
    fin_cases i
    · exact congrFun HV 0
    · exact congrFun HV 1
    · exact congrFun HV 2
  · funext i
    fin_cases i
    · exact congrFun HW 0
    · exact congrFun HW 1
    · exact congrFun HW 2


end ResearchVerification.Friedland.OddBorderSmallMixed

end

-- ResearchVerification.Friedland.OddMixedBlocks
section


/-! Disjoint first-axis blocks of genuine mixed-coordinate old points.
Each block is independently detected using its own first support;
the two long factors at a point are unchanged. -/

namespace ResearchVerification.Friedland.OddMixedBlocks

open scoped BigOperators
open OddBorderMixedAssembly

section Sum

variable {I J R S : Type} [Fintype I] [Fintype J]

def sumX (X : R → I → ℂ) (X' : S → J → ℂ) : R ⊕ S → I ⊕ J → ℂ
  | .inl r,.inl i => X r i
  | .inr r,.inr i => X' r i
  | _,_ => 0

/-- The four evaluation systems restrict to the two disjoint blocks
by exact summation over the actual supported first factors. -/
theorem sum_detector (t : I → ℂ) (t' : J → ℂ)
    (X : R → I → ℂ) (Y Z : R → Fin 2 → ℂ)
    (X' : S → J → ℂ) (Y' Z' : S → Fin 2 → ℂ)
    (h : MixedDetector t X Y Z) (h' : MixedDetector t' X' Y' Z') :
    MixedDetector (Sum.elim t t') (sumX X X') (Sum.elim Y Y') (Sum.elim Z Z') := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (.inl i)) (fun i => q (.inl i))
    (fun i => v (.inl i)) (fun i => w (.inl i))
    (fun i => hrel (.inl i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inl r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inl r))
  obtain ⟨hp',hq',hv',hw'⟩ := h'
    (fun i => p (.inr i)) (fun i => q (.inr i))
    (fun i => v (.inr i)) (fun i => w (.inr i))
    (fun i => hrel (.inr i))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h0 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h1 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h2 (.inr r))
    (fun r => by simpa [Fintype.sum_sum_type,sumX] using h3 (.inr r))
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    cases i with
    | inl i => exact congrFun hp i
    | inr i => exact congrFun hp' i
  · funext i
    cases i with
    | inl i => exact congrFun hq i
    | inr i => exact congrFun hq' i
  · funext i
    cases i with
    | inl i => exact congrFun hv i
    | inr i => exact congrFun hv' i
  · funext i
    cases i with
    | inl i => exact congrFun hw i
    | inr i => exact congrFun hw' i

end Sum

section Product

variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype I]

def prodX (X : G → R → I → ℂ) (r : G × R) (i : G × I) : ℂ :=
  if i.1=r.1 then X r.1 r.2 i.2 else 0

def prodY (Y : G → R → Fin 2 → ℂ) (r : G × R) : Fin 2 → ℂ := Y r.1 r.2

def prodT (t : G → I → ℂ) (i : G × I) : ℂ := t i.1 i.2

/-- Summation over the entire first axis exactly recovers a local
weighted evaluation for the group of the actual old point. -/
theorem weighted_prod (X : G → R → I → ℂ) (g : G) (r : R)
    (u v : G × I → ℂ) :
    (∑ i, u i*prodX X (g,r) i*v i)=∑ i, u (g,i)*X g r i*v (g,i) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ h : G, if h=g then ∑ i : I,u (g,i)*X g r i*v (g,i) else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=g
      · subst h
        simp [prodX]
      · simp [prodX,hh]
    _ = _ := by simp

/-- Arbitrarily many disjoint copies of a detector, with possibly
different genuine head slopes in every group. -/
theorem product_detector (t : G → I → ℂ)
    (X : G → R → I → ℂ) (Y Z : G → R → Fin 2 → ℂ)
    (h : ∀ g, MixedDetector (t g) (X g) (Y g) (Z g)) :
    MixedDetector (prodT t) (prodX X) (prodY Y) (prodY Z) := by
  intro p q v w hrel h0 h1 h2 h3
  have hall (g : G) :
      (∀ i, p (g,i)=0) ∧ (∀ i,q (g,i)=0) ∧
      (∀ i,v (g,i)=0) ∧ (∀ i,w (g,i)=0) := by
    obtain ⟨hp,hq,hv,hw⟩ := h g
      (fun i => p (g,i)) (fun i => q (g,i))
      (fun i => v (g,i)) (fun i => w (g,i))
      (fun i => hrel (g,i))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h0 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (prodT t)
          (fun i => prodY Z (g,r) 0*p i+prodY Z (g,r) 1*v i)
        exact H.symm.trans (h1 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun _ => 1)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        simp only [one_mul,prodY] at H
        exact H.symm.trans (h2 (g,r)))
      (fun r => by
        have H := weighted_prod X g r (fun i => (prodT t i)^2)
          (fun i => prodY Y (g,r) 0*q i+prodY Y (g,r) 1*w i)
        exact H.symm.trans (h3 (g,r)))
    exact ⟨fun i => congrFun hp i,fun i => congrFun hq i,
      fun i => congrFun hv i,fun i => congrFun hw i⟩
  exact ⟨funext fun i => (hall i.1).1 i.2,
    funext fun i => (hall i.1).2.1 i.2,
    funext fun i => (hall i.1).2.2.1 i.2,
    funext fun i => (hall i.1).2.2.2 i.2⟩

end Product


end ResearchVerification.Friedland.OddMixedBlocks

end

-- ResearchVerification.Friedland.OddMixedGrowth
section




/-! Odd first-axis width growth with an odd number of ordinary old
coordinates. A terminal 3- or 5-slice block and arbitrary four-slice
blocks supply the exact mixed detector, with no extra points beyond
the integer rank budget. -/

namespace ResearchVerification.Friedland.OddMixedGrowth

open scoped BigOperators Nat
open OddBorderMixedAssembly OddMixedBlocks

theorem reindex_detector {I J R : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (t : I → ℂ) (X : R → I → ℂ)
    (Y Z : R → Fin 2 → ℂ) (h : MixedDetector t X Y Z) :
    MixedDetector (fun i => t (e i)) (fun r i => X r (e i)) Y Z := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (e.symm i)) (fun i => q (e.symm i))
    (fun i => v (e.symm i)) (fun i => w (e.symm i))
    (fun i => by simpa using hrel (e.symm i))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h0 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i*X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h1 r))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h2 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i^2*X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h3 r))
  exact ⟨funext fun i => by simpa using congrFun hp (e i),
    funext fun i => by simpa using congrFun hq (e i),
    funext fun i => by simpa using congrFun hv (e i),
    funext fun i => by simpa using congrFun hw (e i)⟩

/-- Index the terminal block first and then the four-slice blocks.
The assigned positive head slopes are distinct across every block. -/
def node (b g : ℕ) : Fin b ⊕ (Fin g × Fin 4) → ℕ
  | .inl i => i.val+1
  | .inr (k,i) => b+4*k.val+i.val+1

theorem node_injective (b g : ℕ) : Function.Injective (node b g) := by
  intro i j h
  rcases i with i|⟨k,i⟩ <;> rcases j with j|⟨l,j⟩
  · apply congrArg Sum.inl
    apply Fin.ext
    change i.val+1=j.val+1 at h
    omega
  · have hi := i.isLt
    change i.val+1=b+4*l.val+j.val+1 at h
    omega
  · have hj := j.isLt
    change b+4*k.val+i.val+1=j.val+1 at h
    omega
  · apply congrArg Sum.inr
    have hi := i.isLt
    have hj := j.isLt
    change b+4*k.val+i.val+1=b+4*l.val+j.val+1 at h
    have hk : k.val=l.val := by omega
    have hij : i.val=j.val := by omega
    exact Prod.ext (Fin.ext hk) (Fin.ext hij)

/-- Terminal block of size b with d old points, followed by g
four-slice blocks. The numerical inequality 4d <= 3b+3
is exactly what is needed for the rounded rank budget. -/
theorem width_step_of_terminal (s m n b d g : ℕ)
    (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) (hn : m-s=2*n+1)
    (ha : 2*s+1=b+4*g) (hd : 4*d ≤ 3*b+3)
    (X₀ : Fin d → Fin b → ℂ) (Y₀ Z₀ : Fin d → Fin 2 → ℂ)
    (h₀ : MixedDetector (fun i : Fin b => ((i.val+1:ℕ):ℂ)) X₀ Y₀ Z₀)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let I := Fin a
  let J := Fin b ⊕ (Fin g × Fin 4)
  let S := Fin d ⊕ (Fin g × Fin 3)
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [I,J,a,ha,Nat.mul_comm])
  let t : I → ℂ := fun i => (node b g (e i):ℂ)
  let T (k : Fin g) (i : Fin 4) : ℝ := ((b+4*k.val+i.val+1:ℕ):ℝ)
  have hTpos (k : Fin g) (i : Fin 4) : 0<T k i := by
    dsimp [T]
    positivity
  have hTinj (k : Fin g) : Function.Injective (T k) := by
    intro i j h
    have H : b+4*k.val+i.val+1=b+4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    exact Fin.ext (by omega)
  have hf (k : Fin g) : MixedDetector
      (fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))
      (OddBorderSmallMixed.mixedX 4) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
    simpa [T] using OddBorderSmallMixed.four_detector (T k) (hTpos k) (hTinj k)
  have hprod := product_detector _ _ _ _ hf
  have hsum := sum_detector _ _ _ _ _ _ _ _ h₀ hprod
  have htJ : (fun i : J => (node b g i:ℂ)) =
      Sum.elim (fun i : Fin b => ((i.val+1:ℕ):ℂ))
        (prodT (fun k : Fin g => fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))) := by
    funext i
    rcases i with i|⟨k,i⟩ <;> rfl
  rw [← htJ] at hsum
  have hmixed := reindex_detector e _ _ _ _ hsum
  have ht : Function.Injective t := by
    intro i j h
    apply e.injective
    apply node_injective b g
    dsimp [t] at h
    exact_mod_cast h
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    apply e.injective
    apply node_injective b g
    have H : (node b g (e i))^2=(node b g (e j))^2 := by
      dsimp [t] at h
      exact_mod_cast h
    exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp H
  have ha1 : 1<a := by dsimp [a]; omega
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i ≠ i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha1
    rw [h1] at H
    simp at H
  have hdet := mixed_assemble (D:=Fin n) next hnext t t ht ht2 ht _ _ _ hmixed
  let R := (I × Fin n) ⊕ S
  have hbudget : Fintype.card R ≤ SquareWidthAnchors.expected a m := by
    have H := SquareWidthAnchors.expected_border_budget a m (by dsimp [a]; omega)
      (by exact hm)
    have hwidth : 2*m-a+2=4*n+3 := by dsimp [a]; omega
    rw [hwidth,show a*(4*n+3)=4*(a*n)+3*a by ring] at H
    have hd' : 4*(d+g*3) ≤ 3*a+3 := by dsimp [a]; omega
    have h : a*n+(d+g*3) ≤ SquareWidthAnchors.expected a m := by omega
    simpa [R,I,S] using h
  have hD : Fintype.card (Ordinary (Fin n))=m-s := by
    simp [Ordinary,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hbudget t ht
    _ _ _ hdet hr hb

theorem odd_ordinary_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n+1)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  by_cases h : (2*s+1)%4=3
  · let g := (2*s+1-3)/4
    have ha : 2*s+1=3+4*g := by dsimp [g]; omega
    let T : Fin 3 → ℝ := fun i => ((i.val+1:ℕ):ℝ)
    have ht (i : Fin 3) : 0<T i := by dsimp [T]; positivity
    have hinj : Function.Injective T := by
      intro i j h
      have H : i.val+1=j.val+1 := by
        dsimp [T] at h
        exact_mod_cast h
      exact Fin.ext (by omega)
    have H : MixedDetector (fun i : Fin 3 => ((i.val+1:ℕ):ℂ))
        (OddBorderSmallMixed.mixedX 3) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
      simpa [T] using OddBorderSmallMixed.three_detector T ht hinj
    exact width_step_of_terminal s m n 3 3 g hs hm hn ha (by decide)
      _ _ _ H hr hb
  · let g := (2*s+1-5)/4
    have ha : 2*s+1=5+4*g := by dsimp [g]; omega
    have H : MixedDetector (fun i : Fin 5 => ((i.val+1:ℕ):ℂ))
        OddBorderFive.X OddBorderFive.Y OddBorderFive.Z := by
      have ht : OddBorderFive.T=(fun i : Fin 5 => ((i.val+1:ℕ):ℂ)) := by
        funext i
        simp [OddBorderFive.T,FiveSliceBorderGadget.slope]
      rw [← ht]
      exact five_detector
    exact width_step_of_terminal s m n 5 4 g hs hm hn ha (by decide)
      _ _ _ H hr hb


end ResearchVerification.Friedland.OddMixedGrowth

end

-- ResearchVerification.Friedland.UniversalSquareGrowth
section



/-! Universal odd width growth: split only the parity of the number
of ordinary old coordinates. Combine with the already compiled even
width step to give a single exact anchor-reduction interface. -/

namespace ResearchVerification.Friedland.UniversalSquareGrowth

open SquareWidthAnchors

theorem odd_width_step (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hr : expected (2*s+1) (m+2)=expected (2*s+1) m+(2*s+1))
    (hb : BoundedSquare (2*s+1) m) : BoundedSquare (2*s+1) (m+2) := by
  let n := (m-s)/2
  by_cases h : m-s=2*n
  · exact OddEvenOrdinaryGrowth.width_step s m n hs hm h hr hb
  · have ho : m-s=2*n+1 := by dsimp [n] at h ⊢; omega
    exact OddMixedGrowth.odd_ordinary_step s m n hs hm ho hr hb

/-- Exact width-two growth for every allowed first axis >=4 other
than 5 and 6 (7 is also included, though handled separately upstream). -/
theorem width_step (a m : ℕ) (ha : 4 ≤ a) (ha5 : a ≠ 5)
    (hm : a ≤ m) (hr : expected a (m+2)=expected a m+a)
    (hb : BoundedSquare a m) : BoundedSquare a (m+2) := by
  by_cases h : a%2=0
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s := ⟨a/2,by omega⟩
    exact EvenSquareGrowth.even_width_step s m (by omega) hm hr hb
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s+1 := ⟨a/2,by omega⟩
    exact odd_width_step s m (by omega) hm hr hb

/-- The exact registered H2 reduces solely to the anchor statements
at every allowed first dimension, with all width growth discharged.
The anchor hypotheses remain explicit and are not a claimed proof. -/
theorem literal_h2_of_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m<(a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  apply literal_h2_of_finite_anchors hseed
  intro a m ha h5 _ _ hm hr hb
  exact width_step a m ha h5 hm hr hb


end ResearchVerification.Friedland.UniversalSquareGrowth

end

-- ResearchVerification.Friedland.FourSliceReused
section


/-!
Adapted from the accepted upstream proof (PR 219231).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3.H1.lean
Exact upstream blob: e0e1c875325211cfd1f2133381b2a48087b2ac99.
Licensed under Apache-2.0. Original contributors retain attribution.
Changes: standalone import, namespaced declarations, and exact bounded-square
endpoint. This is reuse of an existing proof, not a new result.
-/
open scoped Nat BigOperators


/-! Generic rank of complex tensors of format (4,m,m).

Use a three-dimensional base and m-3 individual coordinates on each large
axis. Five points occupy the base. Each other group has two points whose
factors are supported in that group and the base. A pair of distinct
one-dimensional groups needs four independent directions. For one group
together with the base, a 28-row projected tangent matrix has a right inverse
modulo two. The 36 base rows have their own binary right inverse. Nonzero
determinants modulo two lift these rank bounds to the complex numbers. A common specialization makes all sectors span. The total
point count is 2m-1.

Dimension counting excludes smaller ranks on a dense open set. The tangent
map yields the matching generic upper bound. For the known rank formula
see [Friedland, equation (5.7)](https://arxiv.org/abs/0805.3777).
-/

namespace ResearchVerification.Friedland.FourSliceReused

def Spans (m : ℕ) : Prop :=
  ∃ a : Fin (2*m-1) → Fin 4 → ℂ, ∃ b c : Fin (2*m-1) → Fin m → ℂ,
    ∀ T : Fin 4 → Fin m → Fin m → ℂ, ∃ u : Fin (2*m-1) → Fin 4 → ℂ,
      ∃ v w : Fin (2*m-1) → Fin m → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))

end ResearchVerification.Friedland.FourSliceReused

namespace ResearchVerification.Friedland.FourSliceReused

abbrev LocalAxis := Option (Fin 3)

/-- The base group is a four-by-three-by-three tensor, with five complete points. -/
def Base (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → Fin 3 → Fin 3 → ℂ, ∃ u : Fin 5 → Fin 4 → ℂ, ∃ v w : Fin 5 → Fin 3 → ℂ,
    ∀ i j k, T i j k = ∑ t, (u t i*(b t j*c t k) + a t i*(v t j*c t k) + a t i*(b t j*w t k))

/-- In a single regular group, none is its one new coordinate. The base
coordinates are some j. Two complete points and ten incoming directions
from the five base points span the two arms and their intersection. -/
def Border (A : Fin 2 → Fin 4 → ℂ) (B C : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) : Prop :=
  ∀ T : Fin 4 → LocalAxis → LocalAxis → ℂ,
    ∃ u : Fin 2 → Fin 4 → ℂ, ∃ v w : Fin 2 → LocalAxis → ℂ, ∃ vb wb : Fin 5 → ℂ,
      ∀ i j k, (j=none ∨ k=none) →
        T i j k = (∑ t, (u t i*(B t j*C t k) + A t i*(v t j*C t k) + A t i*(B t j*w t k))) +
          ∑ t, (a t i*((if j=none then vb t else 0)*k.elim 0 (c t)) +
            a t i*(j.elim 0 (b t)*(if k=none then wb t else 0)))

end ResearchVerification.Friedland.FourSliceReused

namespace ResearchVerification.Friedland.FourSliceReused.Finite

def prodFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A×B ≃ Fin (a*b) :=
  (ea.prodCongr eb).trans finProdFinEquiv
def sumFin {A B : Type} {a b : ℕ} (ea : A ≃ Fin a) (eb : B ≃ Fin b) : A⊕B ≃ Fin (a+b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv

def tab {m n : ℕ} (data : Array ℤ) (i : Fin m) (j : Fin n) : ℤ := data[i.val*n+j.val]?.getD 0
abbrev R₀ := Fin 4 × Fin 3 × Fin 3
abbrev C₀ := Fin 5 × (Fin 4 ⊕ (Fin 3 ⊕ Fin 3))
def r₀ : R₀ ≃ Fin 36 := prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))
def c₀ : C₀ ≃ Fin 50 := prodFin (Equiv.refl _) (sumFin (Equiv.refl _) finSumFinEquiv)

def baseMatrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₀ C₀ ℤ
  | (i,j,k),(t,Sum.inl h) => if h=i then b t j*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inl h)) => if h=j then a t i*c t k else 0
  | (i,j,k),(t,Sum.inr (Sum.inr h)) => if h=k then a t i*b t j else 0

lemma base_of_matrix (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((baseMatrix a b c).map (Int.castRingHom ℂ)).mulVec) :
    Base (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T z.1 z.2.1 z.2.2
  refine ⟨fun t i => y (t,Sum.inl i),fun t j => y (t,Sum.inr (Sum.inl j)),fun t k => y (t,Sum.inr (Sum.inr k)),?_⟩
  intro i j k
  refine (congrFun hy (i,j,k)).symm.trans ?_
  change (∑ z : C₀, ((baseMatrix a b c (i,j,k) z : ℤ) : ℂ)*y z) = _
  simp [baseMatrix,Fintype.sum_prod_type,Fintype.sum_sum_type,apply_ite,Finset.sum_ite_eq',
    mul_comm,mul_assoc,add_assoc]

abbrev R₁ := Fin 4 × (LocalAxis ⊕ Fin 3)
abbrev C₁ := (Fin 2 × (Fin 4 ⊕ (LocalAxis ⊕ LocalAxis))) ⊕ (Fin 5 × Fin 2)
def r₁ : R₁ ≃ Fin 28 := prodFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (Equiv.refl _))
def c₁ : C₁ ≃ Fin 34 :=
  sumFin (prodFin (Equiv.refl _) (sumFin (Equiv.refl _) (sumFin (finSuccEquiv 3).symm (finSuccEquiv 3).symm)))
    (prodFin (Equiv.refl _) (Equiv.refl _))
def coords : R₁ → Fin 4 × LocalAxis × LocalAxis
  | (i,Sum.inl k) => (i,none,k)
  | (i,Sum.inr j) => (i,some j,none)

def borderMatrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ) : Matrix R₁ C₁ ℤ := fun r z =>
  let (i,j,k) := coords r
  match z with
  | Sum.inl (t,Sum.inl h) => if h=i then B t j*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inl h)) => if h=j then A t i*C t k else 0
  | Sum.inl (t,Sum.inr (Sum.inr h)) => if h=k then A t i*B t j else 0
  | Sum.inr (t,h) => if h=0 then (if j=none then a t i*k.elim 0 (c t) else 0)
    else (if k=none then a t i*j.elim 0 (b t) else 0)

lemma border_of_matrix (A : Fin 2 → Fin 4 → ℤ) (B C : Fin 2 → LocalAxis → ℤ)
    (a : Fin 5 → Fin 4 → ℤ) (b c : Fin 5 → Fin 3 → ℤ)
    (hs : Function.Surjective ((borderMatrix A B C a b c).map (Int.castRingHom ℂ)).mulVec) :
    Border (fun t i => (A t i : ℂ)) (fun t i => (B t i : ℂ)) (fun t i => (C t i : ℂ))
      (fun t i => (a t i : ℂ)) (fun t i => (b t i : ℂ)) (fun t i => (c t i : ℂ)) := by
  intro T
  obtain ⟨y,hy⟩ := hs fun z => T (coords z).1 (coords z).2.1 (coords z).2.2
  refine ⟨fun t i => y (Sum.inl (t,Sum.inl i)),fun t j => y (Sum.inl (t,Sum.inr (Sum.inl j))),
    fun t k => y (Sum.inl (t,Sum.inr (Sum.inr k))),fun t => y (Sum.inr (t,0)),fun t => y (Sum.inr (t,1)),?_⟩
  intro i j k he
  obtain ⟨r,hr⟩ : ∃ r : R₁, coords r=(i,j,k) := by
    cases j with
    | none => exact ⟨(i,Sum.inl k),rfl⟩
    | some j =>
      have hk := he.resolve_left (by simp)
      subst k
      exact ⟨(i,Sum.inr j),rfl⟩
  have heq := congrFun hy r
  change (∑ z : C₁, ((borderMatrix A B C a b c r z : ℤ) : ℂ)*y z) = T (coords r).1 (coords r).2.1 (coords r).2.2 at heq
  rw [hr] at heq
  refine heq.symm.trans ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [borderMatrix,hr,apply_ite,Finset.sum_ite_eq']
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fin.sum_univ_two]
    cases j <;> cases k <;> simp [borderMatrix,hr,mul_comm,mul_assoc]

end ResearchVerification.Friedland.FourSliceReused.Finite

namespace ResearchVerification.Friedland.FourSliceReused.Finite.Parity

def intBit (b : Bool) : ℤ := if b then 1 else 0
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma cast_intBit (b : Bool) : ((intBit b : ℤ) : ZMod 2) = fieldBit b := by cases b <;> rfl

lemma fieldBit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

/-- XOR of the columns whose index occurs in the mask. -/
def xorColumns (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => xorColumns cols mask m ^^^ (if mask.testBit m then cols m else 0)

lemma xorColumns_entry (cols : ℕ → ℕ) (mask row m : ℕ) :
    fieldBit ((xorColumns cols mask m).testBit row) =
      ∑ j ∈ Finset.range m, fieldBit ((cols j).testBit row) * fieldBit (mask.testBit j) := by
  induction m with
  | zero => simp [xorColumns, fieldBit]
  | succ m ih =>
    rw [xorColumns, Nat.testBit_xor, fieldBit_xor, ih, Finset.sum_range_succ]
    cases mask.testBit m <;> simp [fieldBit]

lemma complex_surjectivity {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (hab : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

lemma surjective_of_certificate {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = intBit ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, xorColumns cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ := fun j i => intBit ((masks i.val).testBit j.val)
  apply complex_surjectivity A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, fieldBit ((cols k.val).testBit i.val) * fieldBit ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) * ((intBit ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, cast_intBit, cast_intBit]
    _ = ∑ k ∈ Finset.range m, fieldBit ((cols k).testBit i.val) * fieldBit ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => fieldBit ((cols k).testBit i.val) *
        fieldBit ((masks j.val).testBit k)) m
    _ = fieldBit ((xorColumns cols (masks j.val) m).testBit i.val) := (xorColumns_entry _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j; simp [fieldBit]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, fieldBit]

end ResearchVerification.Friedland.FourSliceReused.Finite.Parity

namespace ResearchVerification.Friedland.FourSliceReused.Finite

private lemma reindexed_rank {I K : Type} [Fintype K] {d n : ℕ}
    (M : Matrix I K ℤ) (rows : I ≃ Fin d) (cols : K ≃ Fin n) (words masks : ℕ → ℕ)
    (entries : ∀ i : Fin d, ∀ j : Fin n, M (rows.symm i) (cols.symm j) = Parity.intBit ((words j.val).testBit i.val))
    (checked : ∀ i : Fin d, Parity.xorColumns words (masks i.val) n = 2^i.val) :
    Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  let F : Matrix (Fin d) (Fin n) ℤ := fun i j => M (rows.symm i) (cols.symm j)
  have hs := Parity.surjective_of_certificate F words masks entries checked
  intro y
  obtain ⟨z,hz⟩ := hs fun i => y (rows.symm i)
  refine ⟨fun k => z (cols k),?_⟩
  funext i
  have h := congrFun hz (rows i)
  change (∑ k, ((F (rows i) k : ℤ) : ℂ) * z k) = y (rows.symm (rows i)) at h
  change (∑ k, (M i k : ℂ)*z (cols k)) = y i
  have he := cols.sum_comp (fun j : Fin n => (M i (cols.symm j) : ℂ)*z j)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  simpa only [F,Equiv.symm_apply_apply] using h


namespace BaseWitness

def A : Fin 5 → Fin 4 → ℤ := tab #[1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1]
def B : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1]
def C : Fin 5 → Fin 3 → ℤ := tab #[0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]

def M : Matrix R₀ C₀ ℤ := baseMatrix A B C
private def columnWords : Array ℕ := #[0x120, 0x24000, 0x4800000, 0x900000000, 0x804, 0x4020, 0x20100, 0x9048, 0x12090, 0x24120, 0x9, 0x1200, 0x240000, 0x48000000, 0x40000, 0x200000, 0x1000000, 0x240000, 0x480000, 0x900000, 0x186, 0x30c00, 0x6180000, 0xc30000000, 0x30180000, 0x180c00000, 0xc06000000, 0x209040000, 0x412080000, 0x824100000, 0x10, 0x2000, 0x400000, 0x80000000, 0x80002, 0x400010, 0x2000080, 0x200008, 0x400010, 0x800020, 0x140, 0x28000, 0x5000000, 0xa00000000, 0x28000a05, 0x140005028, 0xa00028140, 0x200008040, 0x400010080, 0x800020100]
private def rightMasks : Array ℕ := #[0x2000005400, 0x500040000, 0x49400590001, 0x2000005000, 0x40000000, 0x48000010004, 0x58000010005, 0x11004c0004, 0x48000010005, 0x320000058a3, 0x5c0340133, 0x49400590011, 0x320000050a3, 0x80000000, 0x48000010024, 0x68000010026, 0x11c04c0104, 0x48000010026, 0x4000, 0x100040000, 0x40000090004, 0x5000, 0x100000000, 0x40000010004, 0x10000, 0x1004c0004, 0x40000010000, 0xc030a00400c, 0x213c4000c, 0x40312c90008, 0xc030a00600c, 0x200000000, 0x40302010004, 0xc030201000c, 0x2038c0008, 0x4030201000c]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0

lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₀ c₀ word mask
  · decide +kernel
  · decide +kernel

end BaseWitness

namespace BorderWitness

def A : Fin 2 → Fin 4 → ℤ := tab #[0, 0, 0, 1, 1, 0, 0, 0]
def B (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 0, 0, 1, 1, 0, 1] t ((finSuccEquiv 3).symm j)
def C (t : Fin 2) (j : LocalAxis) : ℤ := tab #[1, 0, 1, 1, 1, 0, 1, 0] t ((finSuccEquiv 3).symm j)
def a : Fin 5 → Fin 4 → ℤ := tab #[1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1]
def b : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0]
def c : Fin 5 → Fin 3 → ℤ := tab #[0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0]

def M : Matrix R₁ C₁ ℤ := borderMatrix A B C a b c
private def columnWords : Array ℕ := #[0xd, 0x680, 0x34000, 0x1a00000, 0x1a00000, 0x2000000, 0x4000000, 0x8000000, 0x200000, 0x400000, 0x800000, 0x1000000, 0x55, 0x2a80, 0x154000, 0xaa00000, 0x5, 0x10, 0x20, 0x40, 0x51, 0x2, 0x4, 0x8, 0x10004, 0x80020, 0x183060c, 0x2040810, 0x180060c, 0xa002850, 0x140050a, 0xe003870, 0xc18000, 0x2040000]
private def rightMasks : Array ℕ := #[0x111000, 0x200000, 0x101000, 0x10001, 0x20000, 0x40000, 0x31000, 0x1011110b, 0x602037ab, 0x301021ab, 0x200130a2, 0x208020000, 0xa0040040, 0x2280310a0, 0x14000004, 0x101101600, 0x1101000, 0x15101000, 0x200000020, 0x2040000, 0x215105024, 0x100, 0x200, 0x400, 0x508, 0x20, 0x40, 0x80]
private def word (j : ℕ) := columnWords[j]?.getD 0
private def mask (i : ℕ) := rightMasks[i]?.getD 0

lemma rank : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply reindexed_rank M r₁ c₁ word mask
  · decide +kernel
  · decide +kernel

end BorderWitness

end ResearchVerification.Friedland.FourSliceReused.Finite

namespace ResearchVerification.Friedland.FourSliceReused

open _root_.ResearchVerification.Friedland.FourSliceReused.Finite

lemma base_witness : ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Base a b c := by
  exact ⟨_,_,_,base_of_matrix BaseWitness.A BaseWitness.B BaseWitness.C BaseWitness.rank⟩

lemma border_witness : ∃ A : Fin 2 → Fin 4 → ℂ, ∃ B C : Fin 2 → LocalAxis → ℂ,
    ∃ a : Fin 5 → Fin 4 → ℂ, ∃ b c : Fin 5 → Fin 3 → ℂ, Border A B C a b c := by
  exact ⟨_,_,_,_,_,_,border_of_matrix BorderWitness.A BorderWitness.B BorderWitness.C
    BorderWitness.a BorderWitness.b BorderWitness.c BorderWitness.rank⟩

end ResearchVerification.Friedland.FourSliceReused

namespace ResearchVerification.Friedland.FourSliceReused.Grid

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/-- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end ResearchVerification.Friedland.FourSliceReused.Grid

namespace ResearchVerification.Friedland.FourSliceReused.Grid

open MvPolynomial

abbrev Pt (G : Type) := Fin 5 ⊕ (G × Fin 2)
abbrev Axis (G : Type) := Fin 3 ⊕ G
abbrev Dir (I : Type) := Fin 4 ⊕ (I ⊕ I)
abbrev V (G : Type) := (Fin 5 × Dir (Fin 3)) ⊕ (G × Fin 2 × Dir LocalAxis)
abbrev RR (G : Type) := Fin 4 × Axis G × Axis G
abbrev CC (G : Type) := Pt G × Dir (Axis G)
abbrev Pair (G : Type) := {p : G × G // p.1 ≠ p.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := Fin 3 ⊕ (Fin 3 ⊕ Unit)

def arms : Arm → LocalAxis × LocalAxis
  | .inl k => (none,some k)
  | .inr (.inl j) => (some j,none)
  | .inr (.inr _) => (none,none)

def loc {G : Type} (g : G) : LocalAxis → Axis G
  | none => .inr g
  | some j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin 4 × Fin 3 × Fin 3
  | .inr (.inl _) => Fin 4 × Arm
  | .inr (.inr _) => Fin 4

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin 5 × Dir (Fin 3)
  | .inr (.inl _) => (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool)
  | .inr (.inr _) => Fin 2 ⊕ Fin 2

instance {G : Type} (s : Sector G) : Fintype (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row s) := by rcases s with u|g|p <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col s) := by rcases s with u|g|p <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row s → RR G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc g (arms z).1,loc g (arms z).2)
  | .inr (.inr p),i => (i,.inr p.val.1,.inr p.val.2)

def col {G : Type} : (s : Sector G) → Col s → CC G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc g) (loc g)))
  | .inr (.inl g),.inr (t,false) => (.inl t,.inr (.inl (.inr g)))
  | .inr (.inl g),.inr (t,true) => (.inl t,.inr (.inr (.inr g)))
  | .inr (.inr p),.inl t => (.inr (p.val.1,t),.inr (.inr (.inr p.val.2)))
  | .inr (.inr p),.inr t => (.inr (p.val.2,t),.inr (.inl (.inr p.val.1)))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V G → K) : Pt G → Fin 4 → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail (b : Fin 5 → Fin 3 → K) (B : G → Fin 2 → LocalAxis → K) : Pt G → Axis G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (some j)
  | .inr (g,t),.inr h => if h=g then B g t none else 0

def B (x : V G → K) := tail (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V G → K) := tail (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V G → K) (r : RR G) : CC G → K
  | (t,.inl h) => if h=r.1 then B x t r.2.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A x t r.1 * Cc x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A x t r.1 * B x t r.2.1 else 0

def full (x : V G → K) : Matrix (Σ s : Sector G, Row s) (Σ s : Sector G, Col s) K :=
  fun r c => tangent x (row r.1 r.2) (col c.1 c.2)

def block (x : V G → K) (s : Sector G) : Matrix (Row s) (Col s) K :=
  fun r c => tangent x (row s r) (col s c)

lemma tail_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 2) (j : LocalAxis) :
    tail b H (.inr (g,t)) (loc g j) = H g t j := by cases j <;> simp [tail,loc]

lemma base_loc (b : Fin 5 → Fin 3 → K) (H : G → Fin 2 → LocalAxis → K) (g : G) (t : Fin 5) (j : LocalAxis) :
    tail b H (.inl t) (loc g j) = j.elim 0 (b t) := by cases j <;> rfl

omit [DecidableEq G] in
lemma loc_eq (g : G) (j k : LocalAxis) : loc g j=loc g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] (fmap : K →+* L) (b : Fin 5 → Fin 3 → K)
    (H : G → Fin 2 → LocalAxis → K) (t : Pt G) (j : Axis G) :
    fmap (tail b H t j) = tail (fun t j => fmap (b t j)) (fun g t j => fmap (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|h <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma block_eval (x : V G → ℂ) (s : Sector G) :
    (block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s).map (eval x) = block x s := by
  ext r j
  change eval x (tangent MvPolynomial.X (row s r) (col s j)) = tangent x (row s r) (col s j)
  generalize hc : col s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row s => row z.1 z.2) := by
  rintro ⟨i,j|j,k|k⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl k),i,.inr (.inl j)⟩,rfl⟩
  · exact ⟨⟨.inr (.inl j),i,.inl k⟩,rfl⟩
  · by_cases h : j=k
    · subst k
      exact ⟨⟨.inr (.inl j),i,.inr (.inr ())⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(j,k),h⟩),i⟩,rfl⟩

end ResearchVerification.Friedland.FourSliceReused.Grid

namespace ResearchVerification.Friedland.FourSliceReused.Grid

variable {G : Type} [DecidableEq G]

def param (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ)
    (A : G → Fin 2 → Fin 4 → ℂ) (B C : G → Fin 2 → LocalAxis → ℂ) : V G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma base_rank (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hb : Base a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inl ())).mulVec := by
  classical
  let x : V G → ℂ := param a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin 5 × Dir (Fin 3) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin 5 × Dir (Fin 3), tangent x (i,.inl j,.inl k) (col (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin 4 × Arm → ℂ) (i : Fin 4) : LocalAxis → LocalAxis → ℂ
  | none,none => y (i,.inr (.inr ()))
  | none,some k => y (i,.inl k)
  | some j,none => y (i,.inr (.inl j))
  | some _,some _ => 0

lemma target_arms (y : Fin 4 × Arm → ℂ) (i : Fin 4) (r : Arm) :
    target y i (arms r).1 (arms r).2=y (i,r) := by rcases r with k|j|⟨⟩ <;> rfl

lemma arms_hit (r : Arm) : (arms r).1=none ∨ (arms r).2=none := by rcases r with k|j|u <;> simp [arms]

lemma border_rank (g : G) (aa : Fin 2 → Fin 4 → ℂ) (bb cc : Fin 2 → LocalAxis → ℂ)
    (a : Fin 5 → Fin 4 → ℂ) (b c : Fin 5 → Fin 3 → ℂ) (hr : Border aa bb cc a b c) :
    ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inl g))).mulVec := by
  classical
  let x : V G → ℂ := param a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target y)
  let z : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,false) => vb t
    | .inr (t,true) => wb t
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin 2 × Dir LocalAxis) ⊕ (Fin 5 × Bool),
    tangent x (i,loc g (arms r).1,loc g (arms r).2) (col (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms y i r,hu i _ _ (arms_hit r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    rcases r with k|j|⟨⟩ <;> simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc] <;> ring

lemma cross_rank (p : Pair G) : ∃ x : V G → ℂ, Function.Surjective (block x (.inr (.inr p))).mulVec := by
  classical
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let a (g : G) (t : Fin 2) (i : Fin 4) : ℂ :=
    if g=p.val.1 then (if e (.inl t)=i then 1 else 0) else (if e (.inr t)=i then 1 else 0)
  let x : V G → ℂ := param 0 0 0 a (fun _ _ _ => 1) (fun _ _ _ => 1)
  refine ⟨x,?_⟩
  intro y
  refine ⟨fun j => y (e j),?_⟩
  funext i
  change (∑ j : Fin 2 ⊕ Fin 2, tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j)*y (e j))=y i
  have he (j : Fin 2 ⊕ Fin 2) : tangent x (row (.inr (.inr p)) i) (col (.inr (.inr p)) j) =
      (if e j=i then 1 else 0) := by cases j <;> simp [row,col,tangent,x,param,A,B,Cc,tail,a,p.property.symm]
  simp_rw [he]
  have hh := e.sum_comp (fun k => (if k=i then (1:ℂ) else 0)*y k)
  refine hh.trans ?_
  simp only [ite_mul,one_mul,zero_mul]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (Fintype.sum_ite_eq' i (fun j : Fin 4 => y j))
  by_cases hij : j=i <;> simp [hij]
  · exact fun hi => (hi rfl).elim
  · exact fun h => (hij h).elim

end ResearchVerification.Friedland.FourSliceReused.Grid

namespace ResearchVerification.Friedland.FourSliceReused.Grid

variable {G : Type} [DecidableEq G] (x : V G → ℂ)

private lemma arm_base (g : G) (r : Row (.inr (.inl g))) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inl g)) r) (col (.inl ()) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row (.inr (.inl g))) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inl g)) r) (col (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,k|j|⟨⟩⟩ <;> rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

private lemma pair_base (p : Pair G) (r : Fin 4) (z : Col (G:=G) (.inl ())) :
    tangent x (row (.inr (.inr p)) r) (col (.inl ()) z)=0 := by
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

private lemma pair_arm (p : Pair G) (h : G) (r : Fin 4) (z : Col (.inr (.inl h))) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inl h)) z)=0 := by
  rcases p with ⟨⟨g,k⟩,hg⟩
  change g≠k at hg
  rcases z with ⟨t,u|(_|u)|(_|u)⟩|⟨t,_|_⟩ <;>
    by_cases he : g=h <;> by_cases hf : k=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

private lemma pair_other (p q : Pair G) (hpq : p≠q) (r : Fin 4) (z : Fin 2 ⊕ Fin 2) :
    tangent x (row (.inr (.inr p)) r) (col (.inr (.inr q)) z)=0 := by
  rcases p with ⟨⟨a,b⟩,hab⟩
  rcases q with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  cases z <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

lemma off (s t : Sector G) (h : s≠t) (hl : lev s≤lev t) (r : Row s) (z : Col t) :
    tangent x (row s r) (col t z)=0 := by
  rcases s with ⟨⟩|g|p <;> rcases t with ⟨⟩|h'|q
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact arm_base x g r z
  · exact arm_other x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact pair_base x p r z
  · exact pair_arm x p h' r z
  · exact pair_other x p q (fun e => h (e ▸ rfl)) r z

end ResearchVerification.Friedland.FourSliceReused.Grid

namespace ResearchVerification.Friedland.FourSliceReused.Grid

open MvPolynomial

variable {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V G → ℂ) : Matrix (RR G) (CC G) ℂ := tangent x

lemma common (hb : ∃ a b c, Base a b c) (hr : ∃ a b c d e f, Border a b c d e f) :
    ∃ x : V G → ℂ, Function.Surjective (actual x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective (block x s).mulVec := by
    rcases s with ⟨⟩|g|p
    · obtain ⟨a,b,c,h⟩ := hb
      exact base_rank a b c h
    · obtain ⟨a,b,c,d,e,f,h⟩ := hr
      exact border_rank g a b c d e f h
    · exact cross_rank p
  let M (s : Sector G) := block (MvPolynomial.X : V G → MvPolynomial (V G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off x s t h ht i j
    · intro s
      apply cover_matrix _ (block x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual x) (full x) (fun r => row r.1 r.2) (fun j => col j.1 j.2)
    row_surj (fun _ _ => rfl) hfull⟩

lemma action (x : V G → ℂ) (z : CC G → ℂ) (i : Fin 4) (j k : Axis G) :
    (actual x).mulVec z (i,j,k) = ∑ t : Pt G,
      (z (t,.inl i)*(B x t j*Cc x t k) + A x t i*(z (t,.inr (.inl j))*Cc x t k) +
      A x t i*(B x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC G, tangent x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end ResearchVerification.Friedland.FourSliceReused.Grid

namespace ResearchVerification.Friedland.FourSliceReused

open Grid

/-- A three-dimensional base and one extra coordinate per regular group suffice.
The ordered regular pairs are solved first, then the individual borders, then the base. -/
lemma spans_of_blocks (m : ℕ) (hm : 3 ≤ m) (hb : ∃ a b c, Base a b c)
    (hr : ∃ A B C a b c, Border A B C a b c) : Spans m := by
  classical
  let G := Fin (m-3)
  let e : Fin m ≃ Axis G := Fintype.equivOfCardEq (by simp [G,Axis]; omega)
  let p : Fin (2*m-1) ≃ Pt G := Fintype.equivOfCardEq (by simp [G,Pt]; omega)
  obtain ⟨x,hx⟩ := common (G:=G) hb hr
  refine ⟨fun t i => A x (p t) i,fun t j => B x (p t) (e j),fun t k => Cc x (p t) (e k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (e.symm r.2.1) (e.symm r.2.2)
  refine ⟨fun t i => z (p t,.inl i),fun t j => z (p t,.inr (.inl (e j))),
    fun t k => z (p t,.inr (.inr (e k))),?_⟩
  intro i j k
  have h := (congrFun hz (i,e j,e k)).symm
  simp only [Equiv.symm_apply_apply] at h
  rw [action] at h
  exact h.trans (p.sum_comp (fun t => z (t,Sum.inl i)*(B x t (e j)*Cc x t (e k)) +
    A x t i*(z (t,Sum.inr (Sum.inl (e j)))*Cc x t (e k)) +
    A x t i*(B x t (e j)*z (t,Sum.inr (Sum.inr (e k)))))).symm

end ResearchVerification.Friedland.FourSliceReused

namespace ResearchVerification.Friedland.FourSliceReused
open Set
open scoped Topology Nat

lemma ceiling (m : ℕ) (hm : 3 ≤ m) : 4*m^2 ⌈/⌉ (2*m+2) = 2*m-1 := by
  have hd : 0 < 2*m+2 := by omega
  have hprev : 2*m-2+2=2*m := by omega
  have num : 4*m^2=(2*m+2)*(2*m-2)+4 := by
    nlinarith [congrArg (fun x : ℕ => (2*m+2)*x) hprev]
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [num,show 2*m-1=2*m-2+1 by omega,Nat.mul_succ]
    omega
  · by_contra! h
    have hsmall : 4*m^2 ⌈/⌉ (2*m+2) ≤ 2*m-2 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hsmall
    omega

end ResearchVerification.Friedland.FourSliceReused


namespace ResearchVerification.Friedland.FourSliceReused

/-- All widths needed at a=4, with the exact original grid quantifiers. -/
theorem official_four (m : ℕ) (hm : 3 ≤ m) :
    SquareWidthAnchors.BoundedSquare 4 m := by
  apply GenericSquareGrowth.bounded_of_spans
  have hceil : SquareWidthAnchors.expected 4 m=2*m-1 := by
    unfold SquareWidthAnchors.expected
    rw [show 4*m*m=4*m^2 by ring,show 4+m+m-2=2*m+2 by omega]
    exact ceiling m hm
  rw [hceil]
  exact spans_of_blocks m hm base_witness border_witness


end ResearchVerification.Friedland.FourSliceReused

end

-- ResearchVerification.Friedland.H2AnchorEquivalence
section



/-! Exact equivalence between registered square H2 and its remaining
anchors. Axes 3 and 4 have unconditional proofs. All other admissible
axes are >=8. The statement retains the original witness order,
rank, and grid through BoundedSquare. The anchor assertion is NOT
proved by this equivalence. -/

namespace ResearchVerification.Friedland.H2AnchorEquivalence

open SquareWidthAnchors

def H2Exact : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m

def RemainingAnchors : Prop :=
  ∀ a m : ℕ, 8 ≤ a → Anchor a m →
    m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m

/-- The exact original H2 is equivalent to the remaining anchor
assertion, without additional genericity or rank assumptions. -/
theorem exact_equivalence : H2Exact ↔ RemainingAnchors := by
  constructor
  · intro h a m ha hs _
    have hm := hs.1
    have hmul : 2*(m-1) ≤ (a-1)*(m-1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hc : m < (a-1)*(m-1) := by omega
    have he (p : ℕ) : (a,m,m) ≠ (3,2*p+1,2*p+1) := by
      intro H
      have H' := congrArg Prod.fst H
      omega
    exact h a m (by omega) hm hc he (by omega) (by omega) (by omega)
  · intro h
    apply UniversalSquareGrowth.literal_h2_of_anchors
    intro a m ha h5 h6 h7 hs hbound
    by_cases h4 : a=4
    · subst a
      exact FourSliceReused.official_four m (by have H := hs.1; omega)
    · exact h a m (by omega) hs hbound


end ResearchVerification.Friedland.H2AnchorEquivalence

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompleteCoverage
section


/-! Exhaustive exact *arithmetic* coverage of the entire official
square H2. This module contains no finite tensor certificate imports.
The 535 scheduled cases, 107 literal cases, and uniform region
are explicit proof inputs; no such input is asserted as an axiom. -/
namespace ResearchVerification.Friedland.SquareH2.CompleteCoverage

open SquareWidthAnchors
open scoped Nat

def scheduled : Array (ℕ × ℕ) := #[(8,8),(10,11),(10,12),(10,13),(12,13),(12,15),(12,18),(12,20),(12,21),(14,27),(14,30),(14,31),(14,36),(14,37),(14,45),(14,46),(14,57),(14,58),(14,78),(14,79),(14,120),(14,121),(14,246),(14,247),(15,16),(15,18),(15,19),(15,20),(15,21),(15,22),(15,23),(15,24),(15,25),(15,29),(15,30),(15,33),(15,36),(15,39),(15,42),(15,45),(15,50),(15,55),(15,62),(15,69),(15,78),(15,91),(15,110),(15,135),(15,176),(15,247),(15,416),(15,1261),(16,16),(16,17),(16,18),(16,19),(16,21),(16,22),(16,24),(16,25),(16,26),(16,27),(16,29),(16,30),(16,33),(16,34),(16,37),(16,38),(16,42),(16,43),(16,49),(16,50),(16,59),(16,60),(16,72),(16,73),(16,91),(16,92),(16,124),(16,125),(16,189),(16,190),(17,17),(17,19),(17,20),(17,21),(17,22),(17,23),(17,24),(17,25),(17,26),(17,27),(17,28),(17,29),(17,30),(17,33),(17,34),(17,38),(17,41),(17,42),(17,45),(17,48),(17,51),(17,56),(17,59),(17,64),(17,69),(17,76),(17,85),(17,94),(17,105),(17,120),(17,141),(17,168),(17,205),(17,266),(17,375),(17,630),(17,1905),(18,18),(18,19),(18,20),(18,22),(18,23),(18,24),(18,25),(18,27),(18,29),(18,31),(18,32),(18,34),(18,35),(18,37),(18,38),(18,40),(18,41),(18,45),(18,46),(18,50),(18,51),(18,56),(18,57),(18,64),(18,65),(18,75),(18,76),(19,19),(19,20),(19,21),(19,22),(19,24),(19,25),(19,26),(19,27),(19,28),(19,29),(19,30),(19,31),(19,32),(19,33),(19,34),(19,35),(19,36),(19,37),(19,40),(19,41),(19,42),(19,45),(19,46),(19,49),(19,50),(19,53),(19,56),(19,59),(19,62),(19,67),(19,70),(19,75),(19,82),(19,87),(19,94),(19,103),(19,112),(19,123),(19,136),(19,153),(19,176),(19,203),(19,242),(19,297),(19,384),(19,541),(19,908),(19,2737),(20,22),(20,23),(20,24),(20,25),(20,26),(20,27),(20,28),(20,29),(20,30),(20,31),(20,32),(20,33),(20,35),(20,36),(20,37),(20,39),(20,40),(20,42),(20,43),(20,45),(20,46),(20,49),(20,50),(21,21),(21,22),(21,24),(21,25),(21,27),(21,28),(21,29),(21,30),(21,31),(21,32),(21,33),(21,34),(21,35),(21,36),(21,37),(21,38),(21,39),(21,40),(21,41),(22,22),(22,23),(22,24),(22,27),(22,28),(22,29),(22,30),(22,31),(22,32),(22,33),(22,34),(22,35),(22,36),(22,37),(22,38),(22,39),(22,40),(22,41),(22,42),(22,43),(23,25),(23,27),(23,28),(23,29),(23,30),(23,31),(23,32),(23,33),(23,34),(23,35),(23,36),(23,37),(23,38),(23,39),(23,40),(23,41),(23,42),(23,43),(23,44),(23,45),(24,24),(24,25),(24,26),(24,27),(24,28),(24,29),(24,30),(24,31),(24,32),(24,33),(24,34),(24,35),(24,36),(24,37),(24,38),(24,39),(24,40),(24,41),(24,42),(24,43),(24,44),(24,45),(24,46),(24,47),(25,25),(25,26),(25,27),(25,28),(25,29),(25,30),(25,31),(25,32),(25,33),(25,34),(25,35),(25,36),(25,37),(25,38),(25,39),(25,40),(25,41),(25,42),(25,43),(25,44),(25,45),(25,46),(25,47),(25,49),(26,26),(26,27),(26,28),(26,29),(26,30),(26,31),(26,32),(26,33),(26,34),(26,35),(26,36),(26,37),(26,38),(26,39),(26,40),(26,41),(26,42),(26,43),(26,44),(26,45),(26,46),(26,47),(26,48),(26,49),(26,50),(26,51),(27,27),(27,28),(27,29),(27,30),(27,31),(27,32),(27,33),(27,34),(27,35),(27,36),(27,37),(27,38),(27,39),(27,40),(27,41),(27,42),(27,43),(27,44),(27,45),(27,46),(27,47),(27,48),(27,49),(27,50),(27,51),(27,52),(27,53),(28,28),(28,29),(28,30),(28,31),(28,32),(28,33),(28,34),(28,35),(28,36),(28,37),(28,38),(28,39),(28,40),(28,41),(28,42),(28,43),(28,44),(28,45),(28,46),(28,47),(28,48),(28,49),(28,50),(28,51),(28,52),(28,53),(28,54),(28,55),(29,29),(29,30),(29,31),(29,32),(29,33),(29,34),(29,35),(29,36),(29,37),(29,38),(29,39),(29,40),(29,41),(29,42),(29,43),(29,44),(29,45),(29,46),(29,47),(29,48),(29,49),(29,50),(29,51),(29,52),(29,53),(29,54),(29,55),(29,56),(29,57),(30,30),(30,31),(30,32),(30,33),(30,34),(30,35),(30,36),(30,37),(30,38),(30,39),(30,40),(30,41),(30,42),(30,43),(30,44),(30,45),(30,46),(30,47),(30,48),(30,49),(30,50),(30,51),(30,52),(30,53),(30,54),(30,55),(30,56),(30,57),(30,58),(30,59),(31,31),(31,32),(31,33),(31,34),(31,35),(31,36),(31,37),(31,38),(31,39),(31,40),(31,41),(31,42),(31,43),(31,44),(31,45),(31,46),(31,47),(31,48),(31,49),(31,50),(31,51),(31,52),(31,53),(31,54),(31,55),(31,56),(31,57),(31,58),(31,59),(31,60),(31,61)]

def middle : Array (ℕ × ℕ) := #[(16,385),(16,386),(18,88),(18,89),(18,108),(18,109),(18,136),(18,137),(18,184),(18,185),(18,280),(18,281),(18,568),(18,569),(20,54),(20,55),(20,59),(20,60),(20,65),(20,66),(20,72),(20,73),(20,81),(20,82),(20,93),(20,94),(20,107),(20,108),(20,126),(20,127),(20,153),(20,154),(20,194),(20,195),(20,261),(20,262),(20,396),(20,397),(20,801),(20,802)]

def literal : Array (ℕ × ℕ) := #[(23,26),(21,23),(23,24),(21,26),(22,25),(18,26),(23,23),(15,26),(20,21),(18,21),(18,28),(17,35),(19,23),(22,26),(20,20),(20,34),(14,22),(12,71),(17,18),(14,15),(12,45),(14,17),(15,15),(15,17),(12,46),(14,18),(14,20),(14,21),(12,12),(14,23),(12,14),(12,70),(14,26),(12,33),(10,76),(12,25),(12,26),(16,20),(10,36),(10,77),(14,14),(10,16),(10,37),(12,146),(14,16),(10,24),(10,23),(12,17),(12,34),(8,15),(10,10),(12,145),(8,34),(10,17),(8,16),(8,9),(8,10),(8,33),(9,10),(9,12),(9,18),(9,41),(9,217),(11,11),(11,15),(11,17),(11,23),(11,31),(11,60),(11,144),(13,13),(13,15),(13,17),(13,18),(13,20),(13,24),(13,30),(13,36),(13,48),(13,83),(13,153),(13,781),(9,9),(9,11),(9,15),(9,21),(9,28),(9,70),(11,12),(11,16),(11,20),(11,26),(11,36),(11,45),(11,85),(11,441),(13,14),(13,16),(13,19),(13,23),(13,27),(13,33),(13,41),(13,55),(13,66),(13,108),(13,258)]

def caseAt (i : ℕ) : ℕ × ℕ :=
  if i<495 then scheduled[i]?.getD (0,0)
  else if i<535 then middle[i-495]?.getD (0,0)
  else literal[i-535]?.getD (0,0)

def references : ℕ → List (ℕ × ℕ)
  | 8 => [(8,0),(9,590),(10,591),(15,584),(16,589),(33,592),(34,587)]
  | 9 => [(9,617),(10,593),(11,618),(12,594),(15,619),(18,595),(21,620),(28,621),(41,596),(70,622),(217,597)]
  | 10 => [(10,585),(11,1),(12,2),(13,3),(16,576),(17,588),(23,581),(24,580),(36,573),(37,577),(76,569),(77,574)]
  | 11 => [(11,598),(12,623),(15,599),(16,624),(17,600),(20,625),(23,601),(26,626),(31,602),(36,627),(45,628),(60,603),(85,629),(144,604),(441,630)]
  | 12 => [(12,563),(13,4),(14,565),(15,5),(17,582),(18,6),(20,7),(21,8),(25,570),(26,571),(33,568),(34,583),(45,555),(46,559),(70,566),(71,552),(145,586),(146,578)]
  | 13 => [(13,605),(14,631),(15,606),(16,632),(17,607),(18,608),(19,633),(20,609),(23,634),(24,610),(27,635),(30,611),(33,636),(36,612),(41,637),(48,613),(55,638),(66,639),(83,614),(108,640),(153,615),(258,641),(781,616)]
  | 14 => [(14,575),(15,554),(16,579),(17,556),(18,560),(20,561),(21,562),(22,551),(23,564),(26,567),(27,9),(30,10),(31,11),(36,12),(37,13),(45,14),(46,15),(57,16),(58,17),(78,18),(79,19),(120,20),(121,21),(246,22),(247,23)]
  | 15 => [(15,557),(16,24),(17,558),(18,25),(19,26),(20,27),(21,28),(22,29),(23,30),(24,31),(25,32),(26,542),(29,33),(30,34),(33,35),(36,36),(39,37),(42,38),(45,39),(50,40),(55,41),(62,42),(69,43),(78,44),(91,45),(110,46),(135,47),(176,48),(247,49),(416,50),(1261,51)]
  | 16 => [(16,52),(17,53),(18,54),(19,55),(20,572),(21,56),(22,57),(24,58),(25,59),(26,60),(27,61),(29,62),(30,63),(33,64),(34,65),(37,66),(38,67),(42,68),(43,69),(49,70),(50,71),(59,72),(60,73),(72,74),(73,75),(91,76),(92,77),(124,78),(125,79),(189,80),(190,81),(385,495),(386,496)]
  | 17 => [(17,82),(18,553),(19,83),(20,84),(21,85),(22,86),(23,87),(24,88),(25,89),(26,90),(27,91),(28,92),(29,93),(30,94),(33,95),(34,96),(35,546),(38,97),(41,98),(42,99),(45,100),(48,101),(51,102),(56,103),(59,104),(64,105),(69,106),(76,107),(85,108),(94,109),(105,110),(120,111),(141,112),(168,113),(205,114),(266,115),(375,116),(630,117),(1905,118)]
  | 18 => [(18,119),(19,120),(20,121),(21,544),(22,122),(23,123),(24,124),(25,125),(26,540),(27,126),(28,545),(29,127),(31,128),(32,129),(34,130),(35,131),(37,132),(38,133),(40,134),(41,135),(45,136),(46,137),(50,138),(51,139),(56,140),(57,141),(64,142),(65,143),(75,144),(76,145),(88,497),(89,498),(108,499),(109,500),(136,501),(137,502),(184,503),(185,504),(280,505),(281,506),(568,507),(569,508)]
  | 19 => [(19,146),(20,147),(21,148),(22,149),(23,547),(24,150),(25,151),(26,152),(27,153),(28,154),(29,155),(30,156),(31,157),(32,158),(33,159),(34,160),(35,161),(36,162),(37,163),(40,164),(41,165),(42,166),(45,167),(46,168),(49,169),(50,170),(53,171),(56,172),(59,173),(62,174),(67,175),(70,176),(75,177),(82,178),(87,179),(94,180),(103,181),(112,182),(123,183),(136,184),(153,185),(176,186),(203,187),(242,188),(297,189),(384,190),(541,191),(908,192),(2737,193)]
  | 20 => [(20,549),(21,543),(22,194),(23,195),(24,196),(25,197),(26,198),(27,199),(28,200),(29,201),(30,202),(31,203),(32,204),(33,205),(34,550),(35,206),(36,207),(37,208),(39,209),(40,210),(42,211),(43,212),(45,213),(46,214),(49,215),(50,216),(54,509),(55,510),(59,511),(60,512),(65,513),(66,514),(72,515),(73,516),(81,517),(82,518),(93,519),(94,520),(107,521),(108,522),(126,523),(127,524),(153,525),(154,526),(194,527),(195,528),(261,529),(262,530),(396,531),(397,532),(801,533),(802,534)]
  | 21 => [(21,217),(22,218),(23,536),(24,219),(25,220),(26,538),(27,221),(28,222),(29,223),(30,224),(31,225),(32,226),(33,227),(34,228),(35,229),(36,230),(37,231),(38,232),(39,233),(40,234),(41,235)]
  | 22 => [(22,236),(23,237),(24,238),(25,539),(26,548),(27,239),(28,240),(29,241),(30,242),(31,243),(32,244),(33,245),(34,246),(35,247),(36,248),(37,249),(38,250),(39,251),(40,252),(41,253),(43,255)]
  | 23 => [(23,541),(24,537),(25,256),(26,535),(27,257),(28,258),(29,259),(30,260),(31,261),(32,262),(33,263),(34,264),(35,265),(36,266),(37,267),(38,268),(39,269),(40,270),(41,271),(42,272),(43,273),(44,274),(45,275)]
  | 24 => [(24,276),(25,277),(26,278),(27,279),(28,280),(29,281),(30,282),(31,283),(32,284),(33,285),(34,286),(35,287),(36,288),(37,289),(38,290),(39,291),(40,292),(41,293),(42,294),(43,295),(44,296),(45,297),(46,298)]
  | 25 => [(25,300),(26,301),(27,302),(28,303),(29,304),(30,305),(31,306),(32,307),(33,308),(34,309),(35,310),(36,311),(37,312),(38,313),(39,314),(40,315),(41,316),(42,317),(43,318),(44,319),(45,320),(46,321),(47,322),(49,323)]
  | 26 => [(26,324),(27,325),(28,326),(29,327),(30,328),(31,329),(32,330),(33,331),(34,332),(35,333),(36,334),(37,335),(38,336),(39,337),(40,338),(41,339),(42,340),(43,341),(44,342),(45,343),(46,344),(47,345),(48,346),(49,347),(50,348),(51,349)]
  | 27 => [(27,350),(28,351),(29,352),(30,353),(31,354),(32,355),(33,356),(34,357),(35,358),(36,359),(37,360),(38,361),(39,362),(40,363),(41,364),(42,365),(43,366),(44,367),(45,368),(46,369),(47,370),(48,371),(49,372),(50,373),(51,374),(52,375),(53,376)]
  | 28 => [(28,377),(29,378),(30,379),(31,380),(32,381),(33,382),(34,383),(35,384),(36,385),(37,386),(38,387),(39,388),(40,389),(41,390),(42,391),(43,392),(44,393),(45,394),(46,395),(47,396),(48,397),(49,398),(50,399),(51,400),(52,401),(53,402),(54,403),(55,404)]
  | 29 => [(29,405),(30,406),(31,407),(32,408),(33,409),(34,410),(35,411),(36,412),(37,413),(38,414),(39,415),(40,416),(41,417),(42,418),(43,419),(44,420),(45,421),(46,422),(47,423),(48,424),(49,425),(50,426),(51,427),(52,428),(53,429),(54,430),(55,431),(56,432),(57,433)]
  | 30 => [(30,434),(31,435),(32,436),(33,437),(34,438),(35,439),(36,440),(37,441),(38,442),(39,443),(40,444),(41,445),(42,446),(43,447),(44,448),(45,449),(46,450),(47,451),(48,452),(49,453),(50,454),(51,455),(52,456),(53,457),(54,458),(55,459),(56,460),(57,461),(58,462),(59,463)]
  | 31 => [(31,464),(32,465),(33,466),(34,467),(35,468),(36,469),(37,470),(38,471),(39,472),(40,473),(41,474),(42,475),(43,476),(44,477),(45,478),(46,479),(47,480),(48,481),(49,482),(50,483),(51,484),(52,485),(53,486),(54,487),(55,488),(56,489),(57,490),(58,491),(59,492),(60,493),(61,494)]
  | _ => []

def widths (a : ℕ) : List ℕ := (references a).map Prod.fst

def referencesOK (a : ℕ) : Bool :=
  (references a).all (fun p => decide (p.2 < 642 ∧ caseAt p.2=(a,p.1)))

def coversAt (a m : ℕ) : Bool :=
  decide (m < a) || (decide (a+2 ≤ m) &&
    decide (expected a (m-2) + a ≤ expected a m)) || decide (m ∈ widths a)

def scan (a : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => coversAt a m && scan a m

theorem sound_scan (a n : ℕ) (ok : scan a n = true) :
    ∀ w : Fin n, a ≤ w.val →
      (w.val < a+2 ∨ expected a w.val < expected a (w.val-2)+a) →
      w.val ∈ widths a := by
  intro w
  obtain ⟨m,hm⟩ := w
  change a ≤ m → (m < a+2 ∨ expected a m < expected a (m-2)+a) → m ∈ widths a
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at ok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h|rfl
    · exact ih ok.2 h
    · have hh := ok.1
      simp only [coversAt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
      intro h1 h2
      rcases hh with (hlt|hle)|hmem
      · omega
      · omega
      · exact hmem

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover8 : ∀ w : Fin 298,
    8 ≤ w.val →
      (w.val < 8+2 ∨ expected 8 w.val < expected 8 (w.val-2)+8) →
    w.val ∈ widths 8 := by
  exact sound_scan 8 298 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs8 : referencesOK 8=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover9 : ∀ w : Fin 452,
    9 ≤ w.val →
      (w.val < 9+2 ∨ expected 9 w.val < expected 9 (w.val-2)+9) →
    w.val ∈ widths 9 := by
  exact sound_scan 9 452 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs9 : referencesOK 9=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover10 : ∀ w : Fin 652,
    10 ≤ w.val →
      (w.val < 10+2 ∨ expected 10 w.val < expected 10 (w.val-2)+10) →
    w.val ∈ widths 10 := by
  exact sound_scan 10 652 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs10 : referencesOK 10=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover11 : ∀ w : Fin 904,
    11 ≤ w.val →
      (w.val < 11+2 ∨ expected 11 w.val < expected 11 (w.val-2)+11) →
    w.val ∈ widths 11 := by
  exact sound_scan 11 904 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs11 : referencesOK 11=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover12 : ∀ w : Fin 1214,
    12 ≤ w.val →
      (w.val < 12+2 ∨ expected 12 w.val < expected 12 (w.val-2)+12) →
    w.val ∈ widths 12 := by
  exact sound_scan 12 1214 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs12 : referencesOK 12=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover13 : ∀ w : Fin 1588,
    13 ≤ w.val →
      (w.val < 13+2 ∨ expected 13 w.val < expected 13 (w.val-2)+13) →
    w.val ∈ widths 13 := by
  exact sound_scan 13 1588 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs13 : referencesOK 13=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover14 : ∀ w : Fin 2032,
    14 ≤ w.val →
      (w.val < 14+2 ∨ expected 14 w.val < expected 14 (w.val-2)+14) →
    w.val ∈ widths 14 := by
  exact sound_scan 14 2032 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs14 : referencesOK 14=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover15 : ∀ w : Fin 2552,
    15 ≤ w.val →
      (w.val < 15+2 ∨ expected 15 w.val < expected 15 (w.val-2)+15) →
    w.val ∈ widths 15 := by
  exact sound_scan 15 2552 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs15 : referencesOK 15=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover16 : ∀ w : Fin 3154,
    16 ≤ w.val →
      (w.val < 16+2 ∨ expected 16 w.val < expected 16 (w.val-2)+16) →
    w.val ∈ widths 16 := by
  exact sound_scan 16 3154 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs16 : referencesOK 16=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover17 : ∀ w : Fin 3844,
    17 ≤ w.val →
      (w.val < 17+2 ∨ expected 17 w.val < expected 17 (w.val-2)+17) →
    w.val ∈ widths 17 := by
  exact sound_scan 17 3844 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs17 : referencesOK 17=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover18 : ∀ w : Fin 4628,
    18 ≤ w.val →
      (w.val < 18+2 ∨ expected 18 w.val < expected 18 (w.val-2)+18) →
    w.val ∈ widths 18 := by
  exact sound_scan 18 4628 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs18 : referencesOK 18=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover19 : ∀ w : Fin 5512,
    19 ≤ w.val →
      (w.val < 19+2 ∨ expected 19 w.val < expected 19 (w.val-2)+19) →
    w.val ∈ widths 19 := by
  exact sound_scan 19 5512 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs19 : referencesOK 19=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover20 : ∀ w : Fin 6502,
    20 ≤ w.val →
      (w.val < 20+2 ∨ expected 20 w.val < expected 20 (w.val-2)+20) →
    w.val ∈ widths 20 := by
  exact sound_scan 20 6502 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs20 : referencesOK 20=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover21 : ∀ w : Fin 42,
    21 ≤ w.val →
      (w.val < 21+2 ∨ expected 21 w.val < expected 21 (w.val-2)+21) →
    w.val ∈ widths 21 := by
  exact sound_scan 21 42 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs21 : referencesOK 21=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover22 : ∀ w : Fin 44,
    22 ≤ w.val →
      (w.val < 22+2 ∨ expected 22 w.val < expected 22 (w.val-2)+22) →
    w.val ∈ widths 22 := by
  exact sound_scan 22 44 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs22 : referencesOK 22=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover23 : ∀ w : Fin 46,
    23 ≤ w.val →
      (w.val < 23+2 ∨ expected 23 w.val < expected 23 (w.val-2)+23) →
    w.val ∈ widths 23 := by
  exact sound_scan 23 46 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs23 : referencesOK 23=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover24 : ∀ w : Fin 48,
    24 ≤ w.val →
      (w.val < 24+2 ∨ expected 24 w.val < expected 24 (w.val-2)+24) →
    w.val ∈ widths 24 := by
  exact sound_scan 24 48 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs24 : referencesOK 24=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover25 : ∀ w : Fin 50,
    25 ≤ w.val →
      (w.val < 25+2 ∨ expected 25 w.val < expected 25 (w.val-2)+25) →
    w.val ∈ widths 25 := by
  exact sound_scan 25 50 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs25 : referencesOK 25=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover26 : ∀ w : Fin 52,
    26 ≤ w.val →
      (w.val < 26+2 ∨ expected 26 w.val < expected 26 (w.val-2)+26) →
    w.val ∈ widths 26 := by
  exact sound_scan 26 52 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs26 : referencesOK 26=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover27 : ∀ w : Fin 54,
    27 ≤ w.val →
      (w.val < 27+2 ∨ expected 27 w.val < expected 27 (w.val-2)+27) →
    w.val ∈ widths 27 := by
  exact sound_scan 27 54 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs27 : referencesOK 27=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover28 : ∀ w : Fin 56,
    28 ≤ w.val →
      (w.val < 28+2 ∨ expected 28 w.val < expected 28 (w.val-2)+28) →
    w.val ∈ widths 28 := by
  exact sound_scan 28 56 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs28 : referencesOK 28=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover29 : ∀ w : Fin 58,
    29 ≤ w.val →
      (w.val < 29+2 ∨ expected 29 w.val < expected 29 (w.val-2)+29) →
    w.val ∈ widths 29 := by
  exact sound_scan 29 58 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs29 : referencesOK 29=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover30 : ∀ w : Fin 60,
    30 ≤ w.val →
      (w.val < 30+2 ∨ expected 30 w.val < expected 30 (w.val-2)+30) →
    w.val ∈ widths 30 := by
  exact sound_scan 30 60 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs30 : referencesOK 30=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover31 : ∀ w : Fin 62,
    31 ≤ w.val →
      (w.val < 31+2 ∨ expected 31 w.val < expected 31 (w.val-2)+31) →
    w.val ∈ widths 31 := by
  exact sound_scan 31 62 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem refs31 : referencesOK 31=true := by
  decide +kernel

theorem lookup (a m : ℕ) (h : referencesOK a=true) (hm : m∈widths a) :
    ∃ i : Fin 642,caseAt i.val=(a,m) := by
  obtain ⟨p,hp,hpm⟩ := List.mem_map.mp hm
  have J := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact ⟨⟨p.2,J.1⟩,by rw [J.2,hpm]⟩

def FiniteInputs : Prop :=
  ∀ i : Fin 642,BoundedSquare (caseAt i.val).1 (caseAt i.val).2

def UniformInput : Prop :=
  ∀ a m : ℕ,8 ≤ a → a ≤ m →
    (32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)) → BoundedSquare a m

theorem finite_anchor (hf : FiniteInputs) (a m : ℕ)
    (ha : 8 ≤ a) (ha' : a < 32) (h : Anchor a m)
    (hcap : m ≤ a+a*(a-2)*(a-2)+1)
    (hn : a < 21 ∨ m < 2*a) : BoundedSquare a m := by
  have H : a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hlim : m < 298 := by omega
    obtain ⟨i,hi⟩ := lookup 8 m refs8
      (cover8 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 452 := by omega
    obtain ⟨i,hi⟩ := lookup 9 m refs9
      (cover9 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 652 := by omega
    obtain ⟨i,hi⟩ := lookup 10 m refs10
      (cover10 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 904 := by omega
    obtain ⟨i,hi⟩ := lookup 11 m refs11
      (cover11 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 1214 := by omega
    obtain ⟨i,hi⟩ := lookup 12 m refs12
      (cover12 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 1588 := by omega
    obtain ⟨i,hi⟩ := lookup 13 m refs13
      (cover13 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 2032 := by omega
    obtain ⟨i,hi⟩ := lookup 14 m refs14
      (cover14 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 2552 := by omega
    obtain ⟨i,hi⟩ := lookup 15 m refs15
      (cover15 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 3154 := by omega
    obtain ⟨i,hi⟩ := lookup 16 m refs16
      (cover16 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 3844 := by omega
    obtain ⟨i,hi⟩ := lookup 17 m refs17
      (cover17 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 4628 := by omega
    obtain ⟨i,hi⟩ := lookup 18 m refs18
      (cover18 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 5512 := by omega
    obtain ⟨i,hi⟩ := lookup 19 m refs19
      (cover19 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 6502 := by omega
    obtain ⟨i,hi⟩ := lookup 20 m refs20
      (cover20 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 42 := by omega
    obtain ⟨i,hi⟩ := lookup 21 m refs21
      (cover21 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 44 := by omega
    obtain ⟨i,hi⟩ := lookup 22 m refs22
      (cover22 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 46 := by omega
    obtain ⟨i,hi⟩ := lookup 23 m refs23
      (cover23 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 48 := by omega
    obtain ⟨i,hi⟩ := lookup 24 m refs24
      (cover24 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 50 := by omega
    obtain ⟨i,hi⟩ := lookup 25 m refs25
      (cover25 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 52 := by omega
    obtain ⟨i,hi⟩ := lookup 26 m refs26
      (cover26 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 54 := by omega
    obtain ⟨i,hi⟩ := lookup 27 m refs27
      (cover27 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 56 := by omega
    obtain ⟨i,hi⟩ := lookup 28 m refs28
      (cover28 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 58 := by omega
    obtain ⟨i,hi⟩ := lookup 29 m refs29
      (cover29 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 60 := by omega
    obtain ⟨i,hi⟩ := lookup 30 m refs30
      (cover30 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J
  · have hlim : m < 62 := by omega
    obtain ⟨i,hi⟩ := lookup 31 m refs31
      (cover31 ⟨m,hlim⟩ h.1 h.2)
    have J := hf i
    rwa [hi] at J

/-- This is the literal official H2, with its exact integer grid
and quantifier order, once the explicit finite and uniform inputs
have been supplied. No old finite geometry is hidden in the import. -/
theorem exact_of_inputs (hf : FiniteInputs) (hu : UniformInput) :
    H2AnchorEquivalence.H2Exact := by
  apply H2AnchorEquivalence.exact_equivalence.mpr
  intro a m ha h hcap
  by_cases H : 32 ≤ a ∨ (21 ≤ a ∧ 2*a ≤ m)
  · exact hu a m ha h.1 H
  · exact finite_anchor hf a m ha (by omega) h hcap (by omega)

end ResearchVerification.Friedland.SquareH2.CompleteCoverage

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedCoverage
section



/-! This bridge keeps all 107 indices in their existing order. No
certificate is postulated or generated by an external proof oracle. -/
namespace ResearchVerification.Friedland.SquareH2.ProjectedCases

open SquareWidthAnchors LiteralParameterGlue LiteralAdaptedEquations ProjectedHead
open ProjectedBorder CompleteCoverage
local instance primeInst : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def CoreCertificate (a m : ℕ) : Prop :=
  2 ≤ a ∧ ∃ q h k : ℕ, m=q*2+h ∧ expected a m=q*a+k ∧
    ∃ A : Data ℤ a q h k,
    ∃ C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b,
    ∃ e : Fin k → Fin a, CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e ∧
    ∃ S : ∀ b, Pivots (C b) e,
      ∀ v, (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
        (∀ b, Rows (C b) e v (fill (C b) v (recover (S b) v))) → v=0

theorem grid {a m : ℕ} (w : CoreCertificate a m) : BoundedSquare a m := by
  obtain ⟨ha,q,h,k,hm,hr,A,C,e,he,S,H⟩ := w
  exact bounded_of_core a m q h k ha hm hr A C e he S H

def LiteralCertificates : Prop :=
  ∀ i : Fin 107, CoreCertificate (literal[i.val]?.getD (0,0)).1
    (literal[i.val]?.getD (0,0)).2

theorem literal_inputs (L : LiteralCertificates) :
    ∀ i : Fin 107, BoundedSquare (literal[i.val]?.getD (0,0)).1
      (literal[i.val]?.getD (0,0)).2 :=
  fun i => grid (L i)

theorem exact_of_projected
    (old : ∀ i : Fin 535, BoundedSquare (caseAt i.val).1 (caseAt i.val).2)
    (L : LiteralCertificates) (U : UniformInput) : H2AnchorEquivalence.H2Exact := by
  apply exact_of_inputs _ U
  intro i
  by_cases h : i.val < 535
  · exact old ⟨i.val,h⟩
  · have h0 : ¬ i.val < 495 := by omega
    simpa only [caseAt, if_neg h0, if_neg h] using literal_inputs L ⟨i.val-535,by omega⟩

end ResearchVerification.Friedland.SquareH2.ProjectedCases

end

end

section

section

/-! Actual distinguished-cell grid gluing. All cells specialize
polynomials on a single supported factor space. A local witness
has the two center first factors equal; this is essential. -/
namespace ResearchVerification.Friedland.SquareH2.DistinguishedGrid

open Matrix GroupedCollisionGlue MvPolynomial
open scoped BigOperators

variable {G A B : Type} [Fintype G] [Fintype A] [Fintype B]
  [DecidableEq G] [DecidableEq A] [DecidableEq B]

abbrev CellCol (G A B : Type) := A ⊕ ((G × B) ⊕ (G × B))
abbrev GlobalRow (G A B : Type) := A × (G × B) × (G × B)
abbrev GlobalCol (G A B : Type) := (G × G) × (A ⊕ ((G × B) ⊕ (G × B)))
abbrev Param (G A B : Type) := (G × G) × (A ⊕ (B ⊕ B))

def cellMatrix {K : Type} [CommSemiring K] (o : G)
    (xr xc : G → A → K) (y z : G → B → K) :
    Matrix (A × B × B) (CellCol G A B) K :=
  fun q c => match c with
    | .inl i => if i=q.1 then y o q.2.1*z o q.2.2 else 0
    | .inr (.inl (t,j)) => if j=q.2.1 then xc t q.1*z t q.2.2 else 0
    | .inr (.inr (t,k)) => if k=q.2.2 then xr t q.1*y t q.2.1 else 0

def Witness (o : G) : Prop :=
  ∃ xr xc : G → A → ℂ, ∃ y z : G → B → ℂ,
    xr o=xc o ∧ Function.Surjective (cellMatrix o xr xc y z).mulVec

def rowAt (s : G × G) (q : A × B × B) : GlobalRow G A B :=
  (q.1,(s.1,q.2.1),(s.2,q.2.2))

def colAt (o : G) (s : G × G) : CellCol G A B → GlobalCol G A B
  | .inl i => (s,.inl i)
  | .inr (.inl (t,j)) => ((Equiv.swap o s.1 t,s.2),.inr (.inl (s.1,j)))
  | .inr (.inr (t,k)) => ((s.1,Equiv.swap o s.2 t),.inr (.inr (s.2,k)))

def globalX (p : Param G A B → ℂ) (t : G × G) (i : A) : ℂ :=
  p (t,.inl i)
def globalY (p : Param G A B → ℂ) (t : G × G) (j : G × B) : ℂ :=
  if j.1=t.1 then p (t,.inr (.inl j.2)) else 0
def globalZ (p : Param G A B → ℂ) (t : G × G) (k : G × B) : ℂ :=
  if k.1=t.2 then p (t,.inr (.inr k.2)) else 0

noncomputable def localPoly (o : G) (s : G × G) :
    Matrix (A × B × B) (CellCol G A B) (MvPolynomial (Param G A B) ℂ) :=
  cellMatrix o
    (fun t i => X ((s.1,Equiv.swap o s.2 t),.inl i))
    (fun t i => X ((Equiv.swap o s.1 t,s.2),.inl i))
    (fun t j => X ((s.1,Equiv.swap o s.2 t),.inr (.inl j)))
    (fun t k => X ((Equiv.swap o s.1 t,s.2),.inr (.inr k)))

omit [Fintype G] [Fintype A] [Fintype B] in
theorem diagonal (o : G) (s : G × G) (p : Param G A B → ℂ) :
    (tangent (globalX p) (globalY p) (globalZ p)).submatrix
      (rowAt s) (colAt o s)=(localPoly o s).map (eval p) := by
  ext q c
  rcases q with ⟨i,j,k⟩
  rcases c with l|⟨t,l⟩|⟨t,l⟩
  · simp [localPoly,cellMatrix,tangent,rowAt,colAt,globalY,globalZ,Matrix.map_apply,Matrix.submatrix_apply]
    split <;> simp
  · simp [localPoly,cellMatrix,tangent,rowAt,colAt,globalX,globalZ,Matrix.map_apply,Matrix.submatrix_apply]
    split <;> simp
  · simp [localPoly,cellMatrix,tangent,rowAt,colAt,globalX,globalY,Matrix.map_apply,Matrix.submatrix_apply]
    split <;> simp

omit [Fintype G] [Fintype A] [Fintype B] in
/-- Actual columns from one cell have zero restriction to every
different cell, including the central first-axis variations. -/
theorem off_diagonal (o : G) (s t : G × G) (p : Param G A B → ℂ)
    (h : s≠t) (q : A × B × B) (c : CellCol G A B) :
    tangent (globalX p) (globalY p) (globalZ p) (rowAt s q) (colAt o t c)=0 := by
  have H : s.1≠t.1 ∨ s.2≠t.2 := by
    by_contra! hn
    exact h (Prod.ext hn.1 hn.2)
  rcases q with ⟨i,j,k⟩
  rcases c with l|⟨u,l⟩|⟨u,l⟩ <;> rcases H with H|H <;>
    simp [tangent,rowAt,colAt,globalX,globalY,globalZ,H,Ne.symm H,Prod.mk.injEq]

noncomputable def assign (o : G) (s : G × G)
    (xr xc : G → A → ℂ) (y z : G → B → ℂ) : Param G A B → ℂ :=
  fun (t,c) => match c with
    | .inl i => if t.1=s.1 then xr (Equiv.swap o s.2 t.2) i
      else xc (Equiv.swap o s.1 t.1) i
    | .inr (.inl j) => y (Equiv.swap o s.2 t.2) j
    | .inr (.inr k) => z (Equiv.swap o s.1 t.1) k

/-- A given distinguished witness supplies a witness in ANY chosen
cell, with both occurrences of the center assigned the same factor. -/
theorem local_specialization (o : G) (s : G × G) (hw : Witness (A:=A) (B:=B) o) :
    ∃ p : Param G A B → ℂ,
      Function.Surjective ((localPoly o s).map (eval p)).mulVec := by
  obtain ⟨xr,xc,y,z,hcenter,hspan⟩ := hw
  let p := assign o s xr xc y z
  have hx (t : G) (i : A) :
      p ((Equiv.swap o s.1 t,s.2),.inl i)=xc t i := by
    by_cases h : Equiv.swap o s.1 t=s.1
    · have ht : t=o := by
        apply (Equiv.swap o s.1).injective
        simpa using h
      subst t
      simp [p,assign,hcenter]
    · simp [p,assign,h]
  have hxr (t : G) (i : A) :
      p ((s.1,Equiv.swap o s.2 t),.inl i)=xr t i := by
    simp [p,assign]
  have hy (t : G) (j : B) :
      p ((s.1,Equiv.swap o s.2 t),.inr (.inl j))=y t j := by
    simp [p,assign]
  have hz (t : G) (k : B) :
      p ((Equiv.swap o s.1 t,s.2),.inr (.inr k))=z t k := by
    simp [p,assign]
  have hm : (localPoly o s).map (eval p)=cellMatrix o xr xc y z := by
    ext q c
    rcases q with ⟨i,j,k⟩
    rcases c with l|⟨t,l⟩|⟨t,l⟩
    · by_cases H : l=i <;> simp [localPoly,cellMatrix,Matrix.map_apply,H,p,assign]
    · by_cases H : l=j <;> simp [localPoly,cellMatrix,Matrix.map_apply,H,hx,hz]
    · by_cases H : l=k <;> simp [localPoly,cellMatrix,Matrix.map_apply,H,hxr,hy]
  exact ⟨p,by rw [hm]; exact hspan⟩

/-- Finite simultaneous specialization via the product of actual
nonzero polynomials. This never assumes independently chosen
specializations can be glued without a common parameter. -/
theorem simultaneous (o : G) (hw : Witness (A:=A) (B:=B) o) :
    ∃ p : Param G A B → ℂ, ∀ s : G × G,
      Function.Surjective ((localPoly o s).map (eval p)).mulVec := by
  classical
  have H (s : G × G) : ∃ Q : MvPolynomial (Param G A B) ℂ,
      Q≠0 ∧ ∀ p,eval p Q≠0 →
        Function.Surjective ((localPoly o s).map (eval p)).mulVec := by
    obtain ⟨p,hp⟩ := local_specialization o s hw
    exact CommonBorderGlue.surjectivity_polynomial (localPoly o s) p hp
  choose Q hQ hS using H
  let P := ∏ s : G × G,Q s
  have hp : P≠0 := Finset.prod_ne_zero_iff.mpr (fun s _ => hQ s)
  have he : ∃ p : Param G A B → ℂ,eval p P≠0 := by
    by_contra! hn
    apply hp
    apply MvPolynomial.funext
    intro p
    simpa using hn p
  obtain ⟨p,hp'⟩ := he
  refine ⟨p,fun s => hS s p ?_⟩
  have hf : (∏ s : G × G,eval p (Q s))≠0 := by
    simpa only [P,map_prod] using hp'
  exact Finset.prod_ne_zero_iff.mp hf s (Finset.mem_univ s)

/-- Extend and sum cell solutions using the actual original column
maps. Off-diagonal support makes the sum correct on every row. -/
theorem spans (o : G) (hw : Witness (A:=A) (B:=B) o) :
    GenericSquareGrowth.Spans A (G × B) (G × G) := by
  classical
  obtain ⟨p,hp⟩ := simultaneous o hw
  let M := tangent (globalX p) (globalY p) (globalZ p)
  apply GenericSquareGrowth.spans_of_matrix (globalX p) (globalY p) (globalZ p)
  change Function.Surjective M.mulVec
  intro T
  have hcell (s : G × G) : ∃ w : CellCol G A B → ℂ,
      (M.submatrix (rowAt s) (colAt o s)).mulVec w=fun q => T (rowAt s q) := by
    rw [show M.submatrix (rowAt s) (colAt o s)=(localPoly o s).map (eval p) from diagonal o s p]
    exact hp s _
  choose w hw' using hcell
  let extension (s : G × G) (d : GlobalCol G A B) : ℂ :=
    ∑ c : CellCol G A B,if colAt o s c=d then w s c else 0
  refine ⟨fun d => ∑ s : G × G,extension s d,?_⟩
  funext q
  obtain ⟨i,⟨b,j⟩,⟨c,k⟩⟩ := q
  let s := (b,c)
  let l := (i,j,k)
  change M.mulVec (fun d => ∑ t : G × G,extension t d) (rowAt s l)=T (rowAt s l)
  have hsum : M.mulVec (fun d => ∑ t : G × G,extension t d) (rowAt s l)=
      ∑ t : G × G,M.mulVec (extension t) (rowAt s l) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum,Finset.sum_eq_single s]
  · change M.mulVec (fun d => ∑ c : CellCol G A B,if colAt o s c=d then w s c else 0)
      (rowAt s l)=_
    rw [TensorBorderGlue.mulVec_column_extension]
    exact congrFun (hw' s) l
  · intro t _ ht
    change M.mulVec (fun d => ∑ c : CellCol G A B,if colAt o t c=d then w t c else 0)
      (rowAt s l)=0
    rw [TensorBorderGlue.mulVec_column_extension]
    apply Finset.sum_eq_zero
    intro u _
    have H : M (rowAt s l) (colAt o t u)=0 :=
      off_diagonal o s t p (Ne.symm ht) l u
    rw [H,zero_mul]
  · simp

/-- The exact original integer-grid statement, with the perfect point
count as an explicit arithmetic equality. -/
theorem bounded (a d g m : ℕ) (o : Fin g)
    (hm : m=g*d) (hr : SquareWidthAnchors.expected a m=g*g)
    (hw : Witness (A:=Fin a) (B:=Fin d) o) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply GenericSquareGrowth.bounded_of_spans
  let eb : Fin m ≃ Fin g × Fin d := (finCongr hm).trans finProdFinEquiv.symm
  let er : Fin (SquareWidthAnchors.expected a m) ≃ Fin g × Fin g :=
    (finCongr hr).trans finProdFinEquiv.symm
  exact GenericSquareGrowth.reindex (Equiv.refl _) eb er (spans o hw)


end ResearchVerification.Friedland.SquareH2.DistinguishedGrid

end

section

/-! The selector is an untrusted executable producer, not a rank
axiom. It returns original equation codes, after fraction-free
elimination over GF(1009). The selected literal minor is subsequently
checked by the existing sound compact checker. No dense pivot arrays
are stored in the repository. -/

namespace ResearchVerification.Friedland.SquareH2.TransposeMinor1009

open Matrix
open scoped BigOperators

def rowValue (A : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  ((A[i]?.getD #[])[j]?.getD 0)

def select (A : Array (Array ℤ)) (codes : Array ℕ) (n : ℕ) : Array ℕ := Id.run do
  let mut M := A.map (fun row => row.map (· % 1009))
  let mut order := codes
  for k in [:n] do
    let mut p := k
    for j in [k:M.size] do
      if rowValue M j k ≠ 0 then
        p := j
        break
    let a := M[k]?.getD #[]
    let b := M[p]?.getD #[]
    M := (M.set! k b).set! p a
    let u := order[k]?.getD 0
    let v := order[p]?.getD 0
    order := (order.set! k v).set! p u
    let pivot := rowValue M k k
    let upper := M[k]?.getD #[]
    for i in [k+1:M.size] do
      let mut row := M[i]?.getD #[]
      let z := row[k]?.getD 0
      if z ≠ 0 then
        for j in [k:n] do
          row := row.set! j ((pivot*(row[j]?.getD 0)-z*(upper[j]?.getD 0))%1009)
        M := M.set! i row
  return (Array.range n).map (fun j => order[j]?.getD 0)

/-- The pre-permuted selected equation matrix is checked by ordinary
elimination with identity row swaps. It is the transpose of the
selected tensor-column matrix. -/
def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix A.transpose)
    (List.ofFn (fun i : Fin n => (i,i)))

theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : check A=true) : IsUnit (A.map (Int.castRingHom ℂ)) := by
  have H := CompactElimination1009.complex_unit A.transpose
    (List.ofFn (fun i : Fin n => (i,i))) h
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp H
  have he : A.transpose.map (Int.castRingHom ℂ)=
      (A.map (Int.castRingHom ℂ)).transpose := rfl
  rw [he,Matrix.det_transpose] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hd

/-- Transfer a checked minor to its original actual matrix with an
arbitrary selected-column map and an exact row equivalence. -/
theorem surjective {Q D : Type} [Fintype D] [DecidableEq D]
    {n : ℕ} (M : Matrix Q D ℂ) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ Q) (c : Fin n → D)
    (he : ∀ i j,M (e i) (c j)=(A i j:ℂ))
    (h : check A=true) : Function.Surjective M.mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (complex_unit A h)
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin n,if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp_rw [he]
  exact congrFun hv i


end ResearchVerification.Friedland.SquareH2.TransposeMinor1009

end

end

section

section

/-! Fixed distinguished cell, exact modular certificate.
The factors are chosen using the retained common-center grid architecture.
The checker verifies the actual original cell matrix. -/
namespace ResearchVerification.Friedland.SquareH2.GridAnchor7

open Matrix DistinguishedGrid
open scoped Nat

abbrev Row := Fin 9 × Fin 7 × Fin 7
abbrev Col := CellCol (Fin 31) (Fin 9) (Fin 7)
def xrData : Array ℤ := #[1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,
  0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
  0,314,217,376,907,549,322,656,0,0,238,752,9,832,763,168,390,0,0,78,923,767,560,251,224,986,0,0,549,886,369,875,
  969,687,71,0,0,940,593,8,147,401,100,121,0,0,384,622,897,944,124,932,820,0,0,256,595,225,1002,365,1002,429,0,0,
  468,11,844,200,943,38,401,0,0,1001,592,690,195,293,47,68,0,0,546,537,335,379,445,915,51,0,0,362,263,168,701,457,
  52,272,0,0,901,563,961,381,187,282,899,0,0,939,560,254,924,541,556,716,0,0,497,211,282,554,175,879,5,0,0,360,
  722,439,500,479,478,1,0,0,125,375,110,220,70,222,100,0,0,397,275,245,548,889,659,177,0,0,667,130,732,606,30,938,
  741,0,0,997,542,424,534,556,674,164,0,0,787,933,827,318,594,488,896,0,0,580,865,778,183,984,319,266,0,0,135,266,
  886,311,905,826,783,0,0,930,890,786,910,207,380,931,0,0,707,951,986,106,162,734,235]
def xcData : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,482,694,634,873,894,552,162,0,0,795,46,985,316,697,639,886,0,0,656,371,469,261,273,620,605,0,0,609,209,807,619,
  655,449,565,0,0,577,985,201,699,1000,676,992,0,0,956,79,224,739,381,785,532,0,0,669,115,181,214,938,908,329,0,0,
  933,289,25,323,494,341,706,0,0,823,245,919,209,547,1004,72,0,0,350,196,793,902,558,168,977,0,0,230,922,745,847,882,
  158,367,0,0,353,785,410,505,111,674,110,0,0,552,154,929,998,802,14,496,0,0,875,156,429,585,52,70,326,0,0,859,
  481,79,938,468,901,786,0,0,81,21,728,166,119,834,490,0,0,697,130,962,209,40,753,641,0,0,98,493,308,171,993,320,
  86,0,0,168,978,715,447,515,151,711,0,0,256,486,873,879,262,472,661,0,0,686,753,918,23,974,333,547,0,0,709,558,
  228,995,689,600,408,0,0,816,788,715,307,22,715,523,0,0,874,335,134,595,143,559,983]
def yData : Array ℤ := #[1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,402,842,0,0,0,0,0,51,536,0,0,0,0,0,600,
  21,0,0,0,0,0,3,761,0,0,0,0,0,381,508,0,0,0,0,0,988,179,0,0,0,0,0,385,791,0,0,0,
  0,0,0,0,450,759,0,0,0,0,0,591,147,0,0,0,0,0,814,848,0,0,0,0,0,912,664,0,0,0,0,0,
  687,98,0,0,0,0,0,884,902,0,0,0,0,0,629,940,0,0,0,0,0,0,0,713,970,0,0,0,0,0,769,697,
  0,0,0,0,0,539,868,0,0,0,0,0,663,203,0,0,0,0,0,37,599,0,0,0,0,0,385,134,0,0,0,0,
  0,20,600,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,1]
def zData : Array ℤ := #[1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,192,468,0,0,0,0,0,995,56,0,0,0,0,0,384,
  871,0,0,0,0,0,192,286,0,0,0,0,0,333,925,0,0,0,0,0,609,596,0,0,0,0,0,179,13,0,0,0,
  0,0,0,0,951,496,0,0,0,0,0,737,675,0,0,0,0,0,324,933,0,0,0,0,0,839,556,0,0,0,0,0,
  804,11,0,0,0,0,0,358,782,0,0,0,0,0,145,281,0,0,0,0,0,0,0,904,957,0,0,0,0,0,9,480,
  0,0,0,0,0,360,5,0,0,0,0,0,361,256,0,0,0,0,0,672,392,0,0,0,0,0,540,572,0,0,0,0,
  0,458,893,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,1]
def selected : Array ℕ := #[1,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,
  47,48,49,50,51,52,53,54,55,56,57,227,229,231,233,234,235,236,237,9,238,239,240,241,242,243,244,10,245,246,247,248,
  249,250,251,11,252,253,254,255,256,257,258,12,259,260,261,226,262,263,228,264,265,13,230,0,266,267,268,269,270,271,272,14,
  273,274,211,218,225,428,435,442,206,213,220,208,215,222,210,217,224,423,430,437,425,432,439,427,434,441,64,71,78,85,92,99,
  106,422,429,436,113,120,127,134,141,148,155,424,431,438,162,169,176,183,190,197,204,426,433,440,205,212,219,281,288,295,302,309,
  316,323,207,214,221,330,337,344,351,358,365,372,209,216,223,379,386,393,400,407,414,421,2,3,4,5,6,7,8,58,65,93,
  72,79,86,100,59,66,94,73,80,87,101,60,67,95,74,81,88,102,61,68,96,75,82,89,103,62,69,97,76,83,90,104,
  63,70,98,77,84,91,105,107,114,121,128,135,142,149,108,115,122,129,136,143,150,109,116,123,130,137,144,151,110,117,124,131,
  138,145,152,111,118,125,132,139,146,153,112,119,126,133,140,147,154,156,163,170,177,184,191,198,157,164,171,178,185,192,199,158,
  165,172,179,186,193,200,328,335,342,349,356,363,370,159,166,173,180,187,194,201,329,336,343,350,357,364,371,160,167,174,181,188,
  195,202,161,168,175,182,189,196,203,275,276,282,283,289,290,296,297,303,304,310,311,317,318,277,278,284,285,291,292,298,299,305,
  306,312,313,319,320,279,280,286,287,293,294,300,301,307,308,314,315,321,322,324,325,331,332,338,339,345,346,352,353,359,360,366,
  367,326,327,333,334,340,341,347,348,354,355,361,362,368,369,373,374,380,381,387,388,394,395,401,402,408,409,415,416,375,376,382,
  383,389,390,396,397,403,404,410,411,417,418,377,378,384,385,391,392,398,399,405,406,412,413,419,420]
def rowOrder : Array ℕ := #[97,49,56,63,70,77,84,91,50,57,64,71,78,85,92,51,58,65,72,79,86,93,52,59,66,73,80,87,94,53,60,67,
  74,81,88,95,54,61,68,75,82,89,96,43,45,47,0,1,2,3,4,6,5,55,7,8,9,10,11,13,12,62,14,15,
  16,17,18,20,19,69,21,22,23,24,25,27,26,76,28,42,29,30,44,31,32,34,46,48,33,83,35,36,37,38,39,41,
  40,90,146,195,244,293,342,391,111,160,209,125,174,223,139,188,237,141,190,239,143,192,241,145,194,243,288,337,386,435,140,189,
  238,287,336,385,290,339,388,437,142,191,240,289,338,387,292,341,439,390,144,193,242,291,340,389,104,153,202,258,307,356,405,251,
  300,349,118,167,216,272,321,370,419,265,314,363,132,181,230,286,335,384,433,279,328,377,440,434,436,438,398,412,426,98,147,196,
  245,294,343,392,105,154,203,252,301,350,399,112,161,210,259,308,357,406,119,168,217,266,315,364,413,126,175,224,273,322,371,420,
  133,182,231,280,329,378,427,100,149,198,247,296,394,345,107,156,205,254,303,401,352,114,163,212,261,408,310,359,121,170,219,268,
  415,317,366,128,177,226,275,324,422,373,135,184,233,282,331,429,380,102,151,200,249,298,347,396,109,158,207,256,305,354,403,116,
  165,214,263,312,361,410,264,117,166,215,313,362,411,123,124,172,173,221,222,270,271,320,369,418,319,368,417,130,179,228,277,326,
  375,424,137,186,235,284,333,382,431,99,148,197,106,295,155,246,204,344,253,393,302,351,400,101,150,199,108,248,157,395,206,297,
  255,346,304,353,402,103,152,201,110,250,159,299,208,348,257,397,306,355,404,113,162,211,120,169,218,260,267,309,316,358,365,407,
  414,115,164,213,122,262,171,311,220,360,269,409,318,367,416,127,176,225,134,274,183,323,232,372,281,421,330,379,428,129,178,227,
  136,276,185,332,234,325,283,374,381,423,430,131,180,229,138,278,187,327,236,376,285,425,334,383,432]
def rowInverse : Array ℕ := #[46,47,48,49,50,52,51,54,55,56,57,58,60,59,62,63,64,65,66,68,67,70,71,72,73,74,76,75,78,80,81,83,
  84,88,85,90,91,92,93,94,96,95,79,43,82,44,86,45,87,1,8,15,22,29,36,53,2,9,16,23,30,37,61,3,
  10,17,24,31,38,69,4,11,18,25,32,39,77,5,12,19,26,33,40,89,6,13,20,27,34,41,97,7,14,21,28,35,
  42,0,189,329,231,343,273,357,152,196,332,238,346,280,360,104,203,371,245,385,287,295,162,210,374,252,388,301,302,107,217,399,
  259,413,315,427,172,224,402,266,416,322,430,110,126,113,136,116,146,119,98,190,330,232,344,274,358,153,197,334,239,348,281,362,
  105,204,372,246,386,288,296,163,211,375,253,390,303,304,108,218,400,260,414,316,428,173,225,404,267,418,323,432,111,127,114,137,
  117,147,120,99,191,331,233,345,275,359,154,198,336,240,350,282,364,106,205,373,247,387,289,297,164,212,376,254,392,305,306,109,
  219,401,261,415,317,429,174,226,406,268,420,324,434,112,128,115,138,118,148,121,100,192,335,234,347,276,361,159,199,338,241,352,
  283,366,155,206,377,248,389,290,294,169,213,378,255,394,307,308,165,220,403,262,417,318,431,179,227,408,269,422,325,436,175,129,
  122,139,132,149,142,101,193,333,235,351,277,363,160,200,340,242,354,284,368,156,207,379,250,391,291,298,170,214,380,257,396,312,
  309,166,221,405,263,421,319,433,180,228,410,270,419,326,438,176,130,123,140,133,150,143,102,194,337,237,353,278,365,161,201,341,
  244,355,285,369,157,208,381,251,393,292,299,171,215,382,258,397,313,310,167,222,407,265,423,320,435,181,229,411,272,424,327,439,
  177,131,124,141,134,151,145,103,195,339,236,349,279,367,186,202,342,243,356,286,370,158,209,383,249,395,293,300,187,216,384,256,
  398,314,311,168,223,409,264,425,321,437,188,230,412,271,426,328,440,178,183,125,184,135,185,144,182]

def xr (t : Fin 31) (i : Fin 9) : ℤ := xrData[t.val*9+i.val]?.getD 0
def xc (t : Fin 31) (i : Fin 9) : ℤ := xcData[t.val*9+i.val]?.getD 0
def y (t : Fin 31) (i : Fin 7) : ℤ := yData[t.val*7+i.val]?.getD 0
def z (t : Fin 31) (i : Fin 7) : ℤ := zData[t.val*7+i.val]?.getD 0
def rowCode : Row ≃ Fin 441 :=
  ((Equiv.refl (Fin 9)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def colCode : Col ≃ Fin 443 :=
  ((Equiv.refl (Fin 9)).sumCongr
    (((finProdFinEquiv : Fin 31 × Fin 7 ≃ Fin 217).sumCongr
      (finProdFinEquiv : Fin 31 × Fin 7 ≃ Fin 217)).trans finSumFinEquiv)).trans finSumFinEquiv
def forward (i : Fin 441) : Fin 441 :=
  ⟨(rowOrder[i.val]?.getD 0)%441,Nat.mod_lt _ (by decide)⟩
def backward (i : Fin 441) : Fin 441 :=
  ⟨(rowInverse[i.val]?.getD 0)%441,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leftInv : ∀ i : Fin 441,backward (forward i)=i := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rightInv : ∀ i : Fin 441,forward (backward i)=i := by
  decide +kernel
def rowAt' : Fin 441 ≃ Row :=
  (Equiv.mk forward backward leftInv rightInv).trans rowCode.symm
def colAt' (i : Fin 441) : Col :=
  colCode.symm ⟨(selected[i.val]?.getD 0)%443,Nat.mod_lt _ (by decide)⟩
def minor : Matrix (Fin 441) (Fin 441) ℤ :=
  (cellMatrix 0 xr xc y z).submatrix rowAt' colAt'
end ResearchVerification.Friedland.SquareH2.GridAnchor7

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor7

open Matrix DistinguishedGrid
open scoped Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : TransposeMinor1009.check minor=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.GridAnchor7

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor7

open Matrix DistinguishedGrid
open scoped Nat

private theorem center : ∀ i : Fin 9,xr 0 i=xc 0 i := by
  decide +kernel

private theorem entry_eq (q : Row) (c : Col) :
    cellMatrix 0 (fun t i => (xr t i : ℂ)) (fun t i => (xc t i : ℂ))
      (fun t i => (y t i : ℂ)) (fun t i => (z t i : ℂ)) q c =
      (cellMatrix 0 xr xc y z q c : ℂ) := by
  rcases c with i|⟨t,j⟩|⟨t,k⟩
  · by_cases h : i=q.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [cellMatrix,h,Int.cast_mul]

theorem witness : Witness (A:=Fin 9) (B:=Fin 7) (0 : Fin 31) := by
  refine ⟨fun t i => (xr t i : ℂ),fun t i => (xc t i : ℂ),
    fun t i => (y t i : ℂ),fun t i => (z t i : ℂ),?_,?_⟩
  · funext i
    exact_mod_cast center i
  · exact TransposeMinor1009.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) checked

theorem square : SquareWidthAnchors.BoundedSquare 9 217 :=
  DistinguishedGrid.bounded 9 7 31 217 0 (by decide) (by decide) witness


end ResearchVerification.Friedland.SquareH2.GridAnchor7

end

end

section

section

/-! Fixed distinguished cell, exact modular certificate.
The factors are chosen using the retained common-center grid architecture.
The checker verifies the actual original cell matrix. -/
namespace ResearchVerification.Friedland.SquareH2.GridAnchor9

open Matrix DistinguishedGrid
open scoped Nat

abbrev Row := Fin 11 × Fin 9 × Fin 9
abbrev Col := CellCol (Fin 49) (Fin 11) (Fin 9)
def xrData : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,
  0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,
  0,0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,
  0,0,0,0,0,673,926,34,498,195,525,201,635,365,0,0,874,5,766,257,22,27,706,993,50,0,0,647,491,401,72,494,
  390,399,552,587,0,0,502,590,732,709,347,64,242,997,619,0,0,940,537,952,582,449,859,952,566,995,0,0,981,699,790,646,
  939,142,525,479,332,0,0,501,773,697,361,583,353,183,35,291,0,0,82,834,822,181,836,916,137,419,675,0,0,155,43,201,
  635,576,202,821,127,816,0,0,81,961,1007,645,634,253,170,951,406,0,0,413,684,802,598,254,119,711,719,457,0,0,551,740,
  311,711,1004,906,177,663,514,0,0,229,19,624,40,581,648,248,580,451,0,0,906,587,974,12,136,841,329,101,29,0,0,798,
  191,806,1007,431,1008,714,601,550,0,0,648,584,791,168,294,313,580,119,451,0,0,498,62,533,880,577,583,737,859,37,0,0,
  397,404,206,511,709,752,61,368,516,0,0,658,836,966,187,963,754,148,561,26,0,0,806,84,24,728,115,718,589,715,389,0,
  0,356,188,977,658,991,995,268,666,175,0,0,250,707,97,924,697,998,186,548,239,0,0,242,96,54,697,441,154,153,110,870,
  0,0,326,411,467,642,259,518,670,146,248,0,0,480,436,219,344,876,461,134,246,838,0,0,289,57,500,500,981,678,848,297,
  299,0,0,383,617,859,950,241,935,385,879,411,0,0,453,161,554,981,837,891,658,472,28,0,0,489,351,272,469,692,449,284,
  943,197,0,0,628,119,47,405,849,780,940,197,59,0,0,670,119,777,136,442,399,924,799,434,0,0,435,254,191,49,748,302,
  877,208,795,0,0,829,990,335,335,409,129,663,557,177,0,0,263,565,349,455,983,729,606,272,243,0,0,108,631,860,833,147,
  110,686,1001,935,0,0,530,10,947,998,938,712,983,522,153,0,0,746,856,822,790,61,424,625,964,1001,0,0,141,174,788,667,
  137,223,679,44,792,0,0,882,723,661,251,841,211,582,1002,855,0,0,434,988,160,311,711,556,439,142,429]
def xcData : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,
  0,0,0,0,0,743,751,59,990,420,291,814,208,505,0,0,939,138,978,372,376,319,281,339,191,0,0,678,63,566,696,138,
  825,190,983,435,0,0,807,633,353,797,931,715,366,1001,191,0,0,44,185,135,806,347,929,203,918,112,0,0,156,172,131,56,
  260,291,248,342,723,0,0,726,834,594,355,99,315,11,629,923,0,0,465,328,308,590,235,635,642,115,851,0,0,60,222,273,
  332,545,186,191,713,17,0,0,65,652,312,1004,915,19,396,930,735,0,0,976,970,592,410,772,752,579,51,755,0,0,704,251,
  894,288,548,556,666,993,705,0,0,812,423,81,366,226,436,765,433,496,0,0,49,384,144,436,409,53,511,961,350,0,0,202,
  495,995,720,838,132,527,167,853,0,0,80,894,94,107,739,867,1002,323,309,0,0,140,985,1007,209,535,950,908,108,894,0,0,
  698,346,218,852,212,927,730,392,430,0,0,412,530,249,353,69,721,374,420,647,0,0,117,691,1004,636,981,411,738,434,118,0,
  0,614,73,887,776,24,562,76,964,82,0,0,870,302,732,874,492,756,477,174,942,0,0,425,580,309,131,429,713,793,568,716,
  0,0,374,834,417,491,925,719,554,732,268,0,0,806,530,616,2,964,941,427,247,932,0,0,615,62,401,791,88,123,894,257,
  488,0,0,146,957,847,534,197,525,99,683,86,0,0,421,226,110,40,84,904,344,458,933,0,0,670,946,435,826,467,453,993,
  606,825,0,0,321,689,497,638,991,233,88,948,969,0,0,441,867,192,766,637,57,207,331,21,0,0,578,648,960,1006,633,397,
  959,668,856,0,0,887,1,166,820,209,148,116,672,509,0,0,369,505,696,104,3,425,468,287,539,0,0,593,1007,218,729,991,
  705,814,240,416,0,0,99,214,835,799,731,452,438,345,351,0,0,137,582,265,730,440,963,94,196,382,0,0,621,980,195,138,
  523,265,232,335,488,0,0,415,270,291,395,540,337,100,849,299,0,0,664,330,148,780,657,867,291,16,899]
def yData : Array ℤ := #[1,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,244,832,0,0,0,0,0,0,0,457,271,0,0,0,0,
  0,0,0,491,404,0,0,0,0,0,0,0,433,73,0,0,0,0,0,0,0,465,907,0,0,0,0,0,0,0,380,423,
  0,0,0,0,0,0,0,341,396,0,0,0,0,0,0,0,136,429,0,0,0,0,0,0,0,286,836,0,0,0,0,0,
  0,0,0,0,6,423,0,0,0,0,0,0,0,213,298,0,0,0,0,0,0,0,125,68,0,0,0,0,0,0,0,420,
  66,0,0,0,0,0,0,0,934,325,0,0,0,0,0,0,0,420,812,0,0,0,0,0,0,0,684,27,0,0,0,0,
  0,0,0,24,398,0,0,0,0,0,0,0,188,913,0,0,0,0,0,0,0,0,0,988,932,0,0,0,0,0,0,0,
  259,634,0,0,0,0,0,0,0,276,971,0,0,0,0,0,0,0,872,454,0,0,0,0,0,0,0,423,431,0,0,0,
  0,0,0,0,189,305,0,0,0,0,0,0,0,177,810,0,0,0,0,0,0,0,154,477,0,0,0,0,0,0,0,689,
  419,0,0,0,0,0,0,0,0,0,163,966,0,0,0,0,0,0,0,685,557,0,0,0,0,0,0,0,235,369,0,0,
  0,0,0,0,0,758,160,0,0,0,0,0,0,0,98,414,0,0,0,0,0,0,0,551,638,0,0,0,0,0,0,0,
  683,128,0,0,0,0,0,0,0,90,1004,0,0,0,0,0,0,0,815,627,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1]
def zData : Array ℤ := #[1,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,660,496,0,0,0,0,0,0,0,437,254,0,0,0,0,
  0,0,0,869,737,0,0,0,0,0,0,0,553,469,0,0,0,0,0,0,0,589,52,0,0,0,0,0,0,0,12,872,
  0,0,0,0,0,0,0,889,845,0,0,0,0,0,0,0,859,316,0,0,0,0,0,0,0,517,173,0,0,0,0,0,
  0,0,0,0,325,5,0,0,0,0,0,0,0,147,928,0,0,0,0,0,0,0,947,395,0,0,0,0,0,0,0,559,
  162,0,0,0,0,0,0,0,144,523,0,0,0,0,0,0,0,199,622,0,0,0,0,0,0,0,926,814,0,0,0,0,
  0,0,0,912,202,0,0,0,0,0,0,0,680,11,0,0,0,0,0,0,0,0,0,159,581,0,0,0,0,0,0,0,
  155,325,0,0,0,0,0,0,0,145,672,0,0,0,0,0,0,0,693,833,0,0,0,0,0,0,0,831,151,0,0,0,
  0,0,0,0,133,848,0,0,0,0,0,0,0,750,473,0,0,0,0,0,0,0,313,451,0,0,0,0,0,0,0,679,
  211,0,0,0,0,0,0,0,0,0,763,565,0,0,0,0,0,0,0,197,418,0,0,0,0,0,0,0,842,98,0,0,
  0,0,0,0,0,619,671,0,0,0,0,0,0,0,492,566,0,0,0,0,0,0,0,378,513,0,0,0,0,0,0,0,
  957,3,0,0,0,0,0,0,0,406,427,0,0,0,0,0,0,0,195,448,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1]
def selected : Array ℕ := #[1,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,
  51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,
  83,84,85,86,87,88,89,90,91,453,455,457,459,461,462,463,464,465,466,467,11,468,469,470,471,472,473,474,475,476,12,477,
  478,479,480,481,482,483,484,485,13,486,487,488,489,490,491,492,493,494,14,495,496,497,498,499,500,501,502,503,15,504,505,506,
  507,508,509,510,511,512,16,513,514,515,452,516,517,454,518,519,456,520,521,17,458,0,522,523,524,525,526,527,528,529,530,18,
  531,532,424,433,442,451,865,874,883,892,417,426,435,444,419,428,437,446,421,430,439,448,423,432,441,450,858,867,876,885,860,869,
  878,887,862,871,880,889,864,873,882,891,100,109,118,127,136,145,154,163,172,857,866,875,884,181,190,199,208,217,226,235,244,253,
  859,868,877,886,262,271,280,289,298,307,316,325,334,861,870,879,888,343,352,361,370,379,388,397,406,415,863,872,881,890,416,425,
  434,443,541,550,559,568,577,586,595,604,613,418,427,436,445,622,631,640,649,658,667,676,685,694,420,429,438,447,703,712,721,730,
  739,748,757,766,775,422,431,440,449,784,793,802,811,820,829,838,847,856,2,3,92,119,101,110,128,137,146,155,164,93,102,111,
  120,129,138,147,156,165,94,121,103,112,130,139,148,157,166,95,104,113,122,131,140,149,158,167,96,123,105,114,132,141,150,159,
  168,97,106,115,124,133,142,151,160,169,98,125,107,116,134,143,152,161,170,99,108,117,126,135,144,153,162,171,173,182,191,200,
  209,218,227,236,245,174,183,192,201,210,219,228,237,246,535,536,544,545,553,554,562,607,563,571,572,580,581,589,590,598,599,608,
  175,184,193,202,211,220,229,238,247,176,185,194,203,212,221,230,239,248,177,186,195,204,213,222,231,240,249,178,187,196,205,214,
  223,232,241,250,179,188,197,206,215,224,233,242,251,180,189,198,207,216,225,243,234,252,254,263,272,281,290,299,308,317,326,538,
  547,574,556,565,583,592,601,610,255,264,273,282,291,300,309,318,327,537,546,555,564,573,582,591,600,609,4,5,8,6,7,9,
  10,256,265,274,283,292,301,310,319,328,257,266,275,284,293,302,311,320,329,258,267,276,285,294,303,312,321,330,259,268,277,286,
  295,304,313,322,331,260,269,278,287,296,305,314,323,332,261,270,279,288,297,306,315,324,333,335,344,353,362,371,380,389,398,407,
  336,345,354,363,372,381,390,399,408,337,346,355,364,373,382,391,400,409,338,347,356,365,374,383,392,401,410,339,348,357,366,375,
  384,393,402,411,340,349,358,367,376,385,394,403,412,341,350,359,368,377,386,395,404,413,782,791,800,809,818,827,836,845,854,342,
  351,360,369,378,387,396,405,414,783,792,801,810,819,828,837,846,855,533,534,542,543,551,552,560,561,569,570,578,579,587,588,596,
  597,605,606,539,540,548,549,557,558,566,567,575,576,584,585,593,594,602,603,611,612,614,615,686,623,624,632,633,641,642,650,651,
  659,660,668,669,677,678,687,616,617,625,626,634,635,643,644,652,653,661,662,670,671,679,680,688,689,618,619,627,628,636,637,645,
  646,654,655,663,664,672,673,681,682,690,691,620,621,629,630,638,639,647,648,656,657,665,666,674,675,683,684,692,693,695,704,696,
  705,713,714,722,723,731,732,740,741,749,750,758,759,767,768,697,706,698,707,715,716,724,725,733,734,742,743,751,752,760,761,769,
  770,699,700,708,709,717,718,726,727,735,736,744,745,753,754,762,763,771,772,701,702,710,711,719,720,728,729,737,738,746,747,755,
  756,764,765,773,774,776,777,785,786,794,795,803,804,812,813,821,822,830,831,839,840,848,849,778,779,787,788,796,797,805,806,814,
  815,823,824,832,833,841,842,850,851,780,781,789,790,798,799,807,808,816,817,825,826,834,835,843,844,852,853]
def rowOrder : Array ℕ := #[161,81,90,99,108,117,126,135,144,153,82,91,100,109,118,127,136,145,154,83,92,101,110,119,128,137,146,155,84,93,102,111,
  120,129,138,147,156,85,94,103,112,121,130,139,148,157,86,95,104,113,122,131,140,149,158,87,96,105,114,123,132,141,150,159,
  88,97,106,115,124,133,142,151,160,73,75,77,79,0,1,2,3,4,5,6,8,7,89,9,10,11,12,13,14,15,17,16,
  98,18,19,20,21,22,23,24,26,25,107,27,28,29,30,31,32,33,35,34,116,36,37,38,39,40,41,42,44,43,125,45,
  46,47,48,49,50,51,53,52,134,54,72,55,56,74,57,58,76,59,60,62,78,80,61,143,63,64,65,66,67,68,69,71,
  70,152,242,323,404,485,566,647,728,809,179,260,341,422,197,278,359,440,215,296,377,458,233,314,395,476,235,316,397,478,237,318,
  399,480,239,320,401,482,241,322,403,484,559,640,721,802,883,234,315,396,801,477,558,639,720,561,642,723,804,885,236,317,398,479,
  560,641,722,803,563,644,725,806,887,238,319,400,481,562,643,724,805,565,646,727,808,889,240,321,402,483,564,645,726,807,170,251,
  332,413,503,584,665,746,827,494,575,656,737,188,269,350,431,521,602,683,764,845,512,593,674,755,206,287,368,449,539,620,701,782,
  863,530,611,692,773,224,305,386,467,557,638,719,800,881,548,629,710,791,890,882,163,244,325,406,487,568,649,730,811,171,252,333,
  414,495,576,657,738,819,181,262,343,424,505,586,667,748,829,189,270,351,432,513,594,675,756,837,199,280,361,442,523,604,685,766,
  847,207,288,369,450,531,612,693,774,855,217,298,379,460,541,622,703,784,865,225,306,387,468,549,630,711,792,873,165,246,327,408,
  489,570,651,732,813,173,254,335,416,497,578,659,740,821,822,174,255,336,417,498,579,660,741,326,407,488,569,650,731,164,245,812,
  183,264,345,426,507,588,669,750,831,191,272,353,434,515,596,677,758,839,201,282,363,444,525,606,687,768,849,209,290,371,452,533,
  614,695,776,857,219,300,381,867,462,543,624,705,786,227,308,389,875,470,551,632,713,794,167,248,329,410,491,572,653,734,815,176,
  257,338,419,500,581,662,743,824,175,256,337,418,499,580,661,742,823,328,409,490,571,652,733,166,247,814,884,886,888,818,836,854,
  872,184,265,346,427,508,589,670,751,832,193,274,355,436,517,598,679,760,841,202,283,364,445,526,607,688,769,850,211,292,373,454,
  535,616,697,778,859,220,301,382,463,544,625,706,787,868,229,310,391,472,553,634,715,796,877,168,249,330,411,492,573,654,735,816,
  177,258,339,420,501,582,663,744,825,186,267,348,429,510,591,672,753,834,195,276,357,438,519,600,681,762,843,204,285,366,447,528,
  609,690,771,852,213,294,375,456,537,618,699,780,861,222,303,384,465,546,627,708,789,870,231,312,393,474,555,636,717,798,879,232,
  709,313,394,475,556,637,718,799,223,304,385,466,547,628,790,871,880,162,172,243,253,324,334,405,658,486,415,567,496,648,577,729,
  739,810,820,169,421,817,178,250,259,331,340,412,493,574,502,655,583,736,664,745,826,180,190,676,261,271,342,423,504,352,585,747,
  666,433,828,514,595,757,838,182,435,263,192,344,273,425,354,506,516,587,597,668,678,749,759,830,840,185,266,347,194,428,275,509,
  356,590,842,671,437,752,518,833,599,680,761,187,268,349,196,430,277,511,358,592,439,673,520,754,601,835,682,763,844,198,765,613,
  208,279,694,532,289,360,603,441,370,522,451,684,775,846,856,200,767,777,210,281,291,362,372,443,453,524,534,605,615,686,696,848,
  858,203,284,365,212,446,293,527,374,608,455,689,536,770,617,851,698,779,860,205,286,367,214,448,295,529,376,610,772,691,457,853,
  538,619,700,781,862,216,226,783,307,297,550,378,388,469,631,459,712,540,793,621,874,702,864,218,228,299,633,380,309,461,390,542,
  471,623,552,704,714,785,795,866,876,221,302,383,464,545,230,626,311,473,392,707,635,788,554,869,716,797,878]
def rowInverse : Array ℕ := #[77,78,79,80,81,82,83,85,84,87,88,89,90,91,92,93,95,94,97,98,99,100,101,102,103,105,104,107,108,109,110,111,
  112,113,115,114,117,118,119,120,121,122,123,125,124,127,128,129,130,131,132,133,135,134,137,139,140,142,143,145,146,150,147,152,
  153,154,155,156,157,158,160,159,138,73,141,74,144,75,148,76,149,1,10,19,28,37,46,55,64,86,2,11,20,29,38,47,
  56,65,96,3,12,21,30,39,48,57,66,106,4,13,22,31,40,49,58,67,116,5,14,23,32,41,50,59,68,126,6,15,
  24,33,42,51,60,69,136,7,16,25,34,43,52,61,70,151,8,17,26,35,44,53,62,71,161,9,18,27,36,45,54,63,
  72,0,657,308,413,380,503,470,567,675,254,317,658,389,399,488,479,576,678,170,693,326,711,416,513,729,585,747,267,335,694,425,
  714,522,732,594,750,174,765,344,783,434,531,801,603,819,280,353,768,443,786,540,804,612,822,178,837,362,855,452,549,873,621,648,
  293,371,838,461,856,558,878,630,639,182,207,186,220,190,233,194,246,198,162,659,309,414,381,504,471,568,679,255,318,660,390,400,
  489,480,577,680,171,696,327,713,417,514,730,586,748,268,336,697,426,716,523,734,595,752,175,769,345,787,435,532,802,604,820,281,
  354,772,444,788,541,806,613,824,179,841,363,857,453,550,874,622,649,294,372,840,462,860,559,880,631,641,183,208,187,221,191,234,
  195,247,199,163,661,310,407,382,497,472,569,681,256,319,662,391,401,490,481,578,682,172,698,328,715,418,515,731,587,749,269,337,
  701,427,718,524,736,596,754,176,773,346,789,436,533,803,605,821,282,355,776,445,790,542,808,614,826,180,843,364,859,454,551,875,
  623,650,295,373,844,463,862,560,882,632,642,184,209,188,222,192,235,196,248,200,164,663,311,408,383,498,473,570,683,257,320,666,
  392,402,491,482,579,676,173,699,329,717,419,516,733,588,751,270,338,705,428,712,525,740,597,756,177,775,347,791,437,534,805,606,
  823,283,356,778,446,792,543,810,615,830,181,847,365,861,456,552,876,624,651,296,374,845,465,864,561,881,633,643,185,211,189,223,
  193,236,197,249,201,165,665,312,409,384,499,474,571,684,263,321,668,393,403,492,483,580,686,258,700,330,719,420,517,735,589,753,
  276,339,707,429,720,526,742,598,758,271,777,348,793,438,535,807,607,825,289,357,771,447,794,544,812,616,832,284,849,366,863,457,
  553,877,625,652,302,375,842,466,866,562,886,634,644,297,212,202,224,215,237,228,250,241,166,667,313,410,385,500,475,572,685,264,
  322,670,394,404,493,484,581,688,259,702,331,721,421,518,737,590,755,277,340,708,430,722,527,744,599,760,272,774,349,795,439,536,
  809,608,827,290,358,767,448,796,545,814,617,833,285,851,367,865,458,554,879,626,653,303,376,846,467,858,563,884,635,645,298,213,
  203,225,216,238,229,251,242,167,669,314,411,386,501,476,573,687,265,323,664,395,405,494,485,582,690,260,704,332,723,422,519,739,
  591,757,278,341,695,431,724,528,745,600,762,273,779,350,797,440,537,811,609,829,291,359,770,449,798,546,816,618,834,286,853,368,
  867,459,555,883,627,640,304,377,848,468,868,564,888,636,646,299,214,204,226,217,239,230,252,243,168,671,315,412,387,502,477,574,
  689,266,324,672,396,406,495,486,583,691,261,703,333,725,423,520,741,592,759,279,342,709,432,726,529,746,601,763,274,766,351,784,
  441,538,813,610,828,292,360,780,450,785,547,817,619,835,287,839,369,869,460,556,885,628,654,305,378,850,469,870,565,889,637,647,
  300,210,205,227,218,240,231,253,244,169,673,316,415,388,505,478,575,677,509,325,674,397,398,496,487,584,692,262,706,334,727,424,
  521,743,593,761,510,343,710,433,728,530,738,602,764,275,781,352,799,442,539,815,611,831,511,361,782,451,800,548,818,620,836,288,
  854,370,871,455,557,887,629,655,512,379,852,464,872,566,890,638,656,301,307,206,506,219,507,232,508,245,306]

def xr (t : Fin 49) (i : Fin 11) : ℤ := xrData[t.val*11+i.val]?.getD 0
def xc (t : Fin 49) (i : Fin 11) : ℤ := xcData[t.val*11+i.val]?.getD 0
def y (t : Fin 49) (i : Fin 9) : ℤ := yData[t.val*9+i.val]?.getD 0
def z (t : Fin 49) (i : Fin 9) : ℤ := zData[t.val*9+i.val]?.getD 0
def rowCode : Row ≃ Fin 891 :=
  ((Equiv.refl (Fin 11)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def colCode : Col ≃ Fin 893 :=
  ((Equiv.refl (Fin 11)).sumCongr
    (((finProdFinEquiv : Fin 49 × Fin 9 ≃ Fin 441).sumCongr
      (finProdFinEquiv : Fin 49 × Fin 9 ≃ Fin 441)).trans finSumFinEquiv)).trans finSumFinEquiv
def forward (i : Fin 891) : Fin 891 :=
  ⟨(rowOrder[i.val]?.getD 0)%891,Nat.mod_lt _ (by decide)⟩
def backward (i : Fin 891) : Fin 891 :=
  ⟨(rowInverse[i.val]?.getD 0)%891,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leftInv : ∀ i : Fin 891,backward (forward i)=i := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rightInv : ∀ i : Fin 891,forward (backward i)=i := by
  decide +kernel
def rowAt' : Fin 891 ≃ Row :=
  (Equiv.mk forward backward leftInv rightInv).trans rowCode.symm
def colAt' (i : Fin 891) : Col :=
  colCode.symm ⟨(selected[i.val]?.getD 0)%893,Nat.mod_lt _ (by decide)⟩
def minor : Matrix (Fin 891) (Fin 891) ℤ :=
  (cellMatrix 0 xr xc y z).submatrix rowAt' colAt'
end ResearchVerification.Friedland.SquareH2.GridAnchor9

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor9

open Matrix DistinguishedGrid
open scoped Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : TransposeMinor1009.check minor=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.GridAnchor9

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor9

open Matrix DistinguishedGrid
open scoped Nat

private theorem center : ∀ i : Fin 11,xr 0 i=xc 0 i := by
  decide +kernel

private theorem entry_eq (q : Row) (c : Col) :
    cellMatrix 0 (fun t i => (xr t i : ℂ)) (fun t i => (xc t i : ℂ))
      (fun t i => (y t i : ℂ)) (fun t i => (z t i : ℂ)) q c =
      (cellMatrix 0 xr xc y z q c : ℂ) := by
  rcases c with i|⟨t,j⟩|⟨t,k⟩
  · by_cases h : i=q.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [cellMatrix,h,Int.cast_mul]

theorem witness : Witness (A:=Fin 11) (B:=Fin 9) (0 : Fin 49) := by
  refine ⟨fun t i => (xr t i : ℂ),fun t i => (xc t i : ℂ),
    fun t i => (y t i : ℂ),fun t i => (z t i : ℂ),?_,?_⟩
  · funext i
    exact_mod_cast center i
  · exact TransposeMinor1009.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) checked

theorem square : SquareWidthAnchors.BoundedSquare 11 441 :=
  DistinguishedGrid.bounded 11 9 49 441 0 (by decide) (by decide) witness


end ResearchVerification.Friedland.SquareH2.GridAnchor9

end

end

section

section

/-! Fixed distinguished cell, exact modular certificate.
The factors are chosen using the retained common-center grid architecture.
The checker verifies the actual original cell matrix. -/
namespace ResearchVerification.Friedland.SquareH2.GridAnchor11

open Matrix DistinguishedGrid
open scoped Nat

abbrev Row := Fin 13 × Fin 11 × Fin 11
abbrev Col := CellCol (Fin 71) (Fin 13) (Fin 11)
def xrData : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,
  0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,
  0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,
  0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,
  0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,23,243,318,472,467,102,755,405,36,852,629,0,0,1007,704,
  713,663,470,992,225,411,758,696,560,0,0,790,102,203,246,14,410,55,319,886,261,773,0,0,464,902,828,531,677,391,190,163,
  342,47,538,0,0,222,428,704,835,296,901,728,13,206,290,440,0,0,473,71,218,996,96,697,843,212,651,999,758,0,0,257,
  290,72,676,929,546,421,776,321,237,735,0,0,848,179,549,68,172,699,751,728,534,509,885,0,0,799,896,951,711,360,694,673,
  833,82,286,396,0,0,624,947,829,573,251,343,672,981,563,668,37,0,0,152,57,956,322,566,261,152,119,258,339,997,0,0,
  411,311,542,758,410,508,778,935,507,27,638,0,0,121,909,935,894,546,37,44,269,151,81,286,0,0,865,953,107,179,436,545,
  907,294,52,130,472,0,0,826,751,625,121,472,244,25,831,482,866,148,0,0,810,835,838,936,574,504,100,283,1001,184,129,0,
  0,732,10,670,194,363,34,112,532,936,373,190,0,0,63,232,130,943,849,871,585,641,500,670,103,0,0,717,16,203,42,540,
  180,225,358,178,347,864,0,0,299,241,578,1008,616,859,632,803,697,435,191,0,0,648,156,575,543,73,706,187,166,224,945,518,
  0,0,660,902,292,394,818,467,476,462,300,561,888,0,0,614,773,842,738,445,310,4,926,299,849,374,0,0,546,566,301,437,
  26,107,131,66,302,873,289,0,0,570,914,333,358,624,178,747,868,747,643,52,0,0,588,260,349,397,171,476,31,510,603,603,
  772,0,0,249,699,100,761,125,296,800,523,140,14,736,0,0,560,68,390,312,518,616,375,78,181,698,984,0,0,501,63,444,
  97,433,944,843,267,764,190,578,0,0,966,709,352,146,244,731,541,905,156,357,385,0,0,334,649,168,373,139,782,642,316,889,
  787,869,0,0,235,185,647,438,974,645,327,812,197,321,323,0,0,70,236,109,42,781,600,636,240,421,353,543,0,0,207,282,
  317,448,1006,746,138,538,877,32,853,0,0,196,470,386,883,267,448,470,399,600,913,220,0,0,19,994,511,654,650,163,69,229,
  544,703,167,0,0,891,442,629,951,612,997,751,421,439,722,767,0,0,497,655,332,90,606,969,641,703,326,579,94,0,0,511,
  707,459,107,845,982,489,8,702,125,500,0,0,353,165,236,288,348,979,820,22,126,135,980,0,0,484,411,782,133,850,87,709,
  81,716,139,12,0,0,58,456,401,227,987,327,573,289,481,291,473,0,0,870,399,976,647,876,828,609,679,660,461,238,0,0,
  991,183,377,971,265,174,972,107,694,501,988,0,0,1002,675,919,799,904,68,193,962,301,103,765,0,0,44,215,342,507,927,750,
  583,282,766,46,507,0,0,875,701,746,793,305,19,103,307,585,579,344,0,0,996,829,881,908,433,182,458,538,391,406,643,0,
  0,159,860,150,206,95,446,681,666,972,538,945,0,0,145,196,954,779,958,55,10,976,807,394,293,0,0,317,243,761,542,705,
  606,379,650,871,737,958,0,0,252,452,990,440,657,691,475,521,567,394,910,0,0,514,880,857,364,912,510,869,292,844,658,729,
  0,0,612,163,922,975,337,330,218,768,977,607,67,0,0,446,248,697,639,523,113,673,277,840,482,507,0,0,17,942,141,735,
  989,896,720,227,610,216,739,0,0,390,257,738,58,573,445,523,806,280,953,216,0,0,686,211,798,563,742,87,782,681,296,623,
  559,0,0,710,100,135,483,344,583,725,487,185,329,344,0,0,940,999,107,222,492,405,74,976,587,831,756]
def xcData : Array ℤ := #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
  0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,859,419,678,806,786,850,542,633,529,928,160,0,0,265,920,
  205,37,318,897,861,923,513,924,497,0,0,1,110,193,938,998,452,274,502,851,553,392,0,0,149,894,542,1,148,145,583,787,
  141,291,46,0,0,1007,935,777,450,0,445,559,736,738,403,483,0,0,693,334,692,92,998,323,210,582,164,997,978,0,0,564,
  210,551,34,909,762,683,158,664,122,247,0,0,676,669,382,821,416,270,350,44,526,455,224,0,0,721,911,812,888,644,737,318,
  41,10,517,447,0,0,987,929,860,351,386,883,744,142,440,763,979,0,0,785,409,778,776,949,6,754,468,176,700,247,0,0,
  718,663,778,362,381,757,841,116,645,630,916,0,0,798,346,781,799,81,851,187,123,1000,604,630,0,0,424,357,372,117,871,977,
  716,386,649,934,137,0,0,591,963,129,657,612,245,42,510,187,918,736,0,0,410,372,91,972,301,353,556,729,415,897,14,0,
  0,735,138,31,544,913,939,262,337,791,383,405,0,0,436,330,973,814,947,424,26,490,917,404,951,0,0,591,212,763,17,971,
  687,369,583,854,240,117,0,0,804,804,679,188,792,620,649,178,993,442,457,0,0,269,973,586,841,333,922,516,730,939,987,136,
  0,0,440,509,765,536,9,363,960,250,782,840,883,0,0,405,314,725,642,736,906,573,274,733,503,659,0,0,209,656,694,478,
  692,262,335,400,404,259,480,0,0,273,73,400,1004,162,81,345,584,1,824,885,0,0,746,486,992,581,557,494,353,345,764,364,
  725,0,0,142,262,171,97,160,219,44,368,119,448,53,0,0,84,584,127,6,648,741,977,965,703,512,92,0,0,953,592,685,
  473,378,738,839,7,171,293,938,0,0,612,564,559,520,642,265,765,739,577,196,494,0,0,365,17,22,552,368,173,537,949,89,
  741,733,0,0,650,180,398,427,598,255,728,913,194,488,547,0,0,867,223,940,637,176,266,13,425,678,220,278,0,0,807,466,
  520,869,733,846,730,838,37,145,560,0,0,403,136,221,196,164,583,591,737,135,33,424,0,0,936,398,555,956,435,294,880,225,
  976,309,350,0,0,654,2,189,447,925,578,124,256,107,68,625,0,0,481,186,233,4,266,193,505,327,162,521,952,0,0,298,
  408,649,808,163,175,370,25,338,678,801,0,0,932,462,135,806,620,801,853,722,117,676,466,0,0,1008,778,569,328,652,797,848,
  658,131,826,63,0,0,598,367,803,763,93,970,878,790,45,930,86,0,0,893,142,981,597,328,590,222,293,394,165,682,0,0,
  141,569,755,111,343,325,995,124,714,196,224,0,0,111,223,880,507,793,416,684,471,247,366,4,0,0,424,579,229,89,321,256,
  949,527,562,482,715,0,0,212,770,108,349,936,418,962,396,117,803,372,0,0,808,643,762,763,221,717,739,186,284,625,229,0,
  0,895,818,380,260,398,37,671,121,360,299,685,0,0,681,114,884,122,670,145,69,627,480,693,203,0,0,818,778,619,197,845,
  385,134,145,344,944,145,0,0,662,148,861,446,77,11,218,688,50,959,771,0,0,544,983,548,347,62,809,888,43,42,114,267,
  0,0,279,54,310,380,331,551,424,99,932,645,232,0,0,523,847,12,514,965,691,750,565,515,283,413,0,0,705,949,747,84,
  247,41,301,299,359,553,945,0,0,816,485,753,730,747,593,145,695,830,193,622,0,0,801,887,679,325,433,870,289,135,340,764,
  997,0,0,347,876,378,164,282,116,385,958,541,674,464,0,0,555,956,461,491,604,573,511,724,756,65,202]
def yData : Array ℤ := #[1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,359,468,0,0,0,0,0,
  0,0,0,0,994,801,0,0,0,0,0,0,0,0,0,604,458,0,0,0,0,0,0,0,0,0,247,313,0,0,0,0,
  0,0,0,0,0,599,426,0,0,0,0,0,0,0,0,0,141,771,0,0,0,0,0,0,0,0,0,461,337,0,0,0,
  0,0,0,0,0,0,450,540,0,0,0,0,0,0,0,0,0,47,282,0,0,0,0,0,0,0,0,0,250,228,0,0,
  0,0,0,0,0,0,0,632,268,0,0,0,0,0,0,0,0,0,0,0,481,785,0,0,0,0,0,0,0,0,0,141,
  111,0,0,0,0,0,0,0,0,0,886,807,0,0,0,0,0,0,0,0,0,137,196,0,0,0,0,0,0,0,0,0,
  605,803,0,0,0,0,0,0,0,0,0,90,143,0,0,0,0,0,0,0,0,0,169,362,0,0,0,0,0,0,0,0,
  0,543,241,0,0,0,0,0,0,0,0,0,5,430,0,0,0,0,0,0,0,0,0,646,329,0,0,0,0,0,0,0,
  0,0,264,843,0,0,0,0,0,0,0,0,0,0,0,439,776,0,0,0,0,0,0,0,0,0,769,631,0,0,0,0,
  0,0,0,0,0,554,375,0,0,0,0,0,0,0,0,0,677,913,0,0,0,0,0,0,0,0,0,294,226,0,0,0,
  0,0,0,0,0,0,132,807,0,0,0,0,0,0,0,0,0,844,767,0,0,0,0,0,0,0,0,0,126,659,0,0,
  0,0,0,0,0,0,0,899,295,0,0,0,0,0,0,0,0,0,794,190,0,0,0,0,0,0,0,0,0,829,788,0,
  0,0,0,0,0,0,0,0,0,0,344,21,0,0,0,0,0,0,0,0,0,710,702,0,0,0,0,0,0,0,0,0,
  66,962,0,0,0,0,0,0,0,0,0,693,936,0,0,0,0,0,0,0,0,0,818,440,0,0,0,0,0,0,0,0,
  0,1004,270,0,0,0,0,0,0,0,0,0,362,916,0,0,0,0,0,0,0,0,0,550,1008,0,0,0,0,0,0,0,
  0,0,122,364,0,0,0,0,0,0,0,0,0,752,324,0,0,0,0,0,0,0,0,0,537,472,0,0,0,0,0,0,
  0,0,0,0,0,562,398,0,0,0,0,0,0,0,0,0,920,550,0,0,0,0,0,0,0,0,0,211,456,0,0,0,
  0,0,0,0,0,0,116,1,0,0,0,0,0,0,0,0,0,798,181,0,0,0,0,0,0,0,0,0,94,197,0,0,
  0,0,0,0,0,0,0,353,429,0,0,0,0,0,0,0,0,0,270,368,0,0,0,0,0,0,0,0,0,900,871,0,
  0,0,0,0,0,0,0,0,638,54,0,0,0,0,0,0,0,0,0,820,811,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,0,1]
def zData : Array ℤ := #[1,0,1,0,1,0,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,
  0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,516,728,0,0,0,0,0,
  0,0,0,0,198,74,0,0,0,0,0,0,0,0,0,865,606,0,0,0,0,0,0,0,0,0,64,883,0,0,0,0,
  0,0,0,0,0,299,263,0,0,0,0,0,0,0,0,0,581,738,0,0,0,0,0,0,0,0,0,790,141,0,0,0,
  0,0,0,0,0,0,27,346,0,0,0,0,0,0,0,0,0,79,762,0,0,0,0,0,0,0,0,0,593,168,0,0,
  0,0,0,0,0,0,0,732,636,0,0,0,0,0,0,0,0,0,0,0,956,67,0,0,0,0,0,0,0,0,0,0,
  536,0,0,0,0,0,0,0,0,0,809,196,0,0,0,0,0,0,0,0,0,476,388,0,0,0,0,0,0,0,0,0,
  632,721,0,0,0,0,0,0,0,0,0,676,539,0,0,0,0,0,0,0,0,0,434,723,0,0,0,0,0,0,0,0,
  0,76,710,0,0,0,0,0,0,0,0,0,926,1007,0,0,0,0,0,0,0,0,0,766,152,0,0,0,0,0,0,0,
  0,0,946,825,0,0,0,0,0,0,0,0,0,0,0,552,977,0,0,0,0,0,0,0,0,0,506,831,0,0,0,0,
  0,0,0,0,0,1003,885,0,0,0,0,0,0,0,0,0,708,916,0,0,0,0,0,0,0,0,0,465,404,0,0,0,
  0,0,0,0,0,0,19,192,0,0,0,0,0,0,0,0,0,168,490,0,0,0,0,0,0,0,0,0,280,305,0,0,
  0,0,0,0,0,0,0,824,399,0,0,0,0,0,0,0,0,0,540,68,0,0,0,0,0,0,0,0,0,825,317,0,
  0,0,0,0,0,0,0,0,0,0,129,892,0,0,0,0,0,0,0,0,0,826,8,0,0,0,0,0,0,0,0,0,
  90,677,0,0,0,0,0,0,0,0,0,770,54,0,0,0,0,0,0,0,0,0,444,999,0,0,0,0,0,0,0,0,
  0,676,530,0,0,0,0,0,0,0,0,0,957,449,0,0,0,0,0,0,0,0,0,855,628,0,0,0,0,0,0,0,
  0,0,758,982,0,0,0,0,0,0,0,0,0,874,57,0,0,0,0,0,0,0,0,0,91,445,0,0,0,0,0,0,
  0,0,0,0,0,21,581,0,0,0,0,0,0,0,0,0,77,193,0,0,0,0,0,0,0,0,0,444,211,0,0,0,
  0,0,0,0,0,0,495,789,0,0,0,0,0,0,0,0,0,232,850,0,0,0,0,0,0,0,0,0,469,781,0,0,
  0,0,0,0,0,0,0,814,825,0,0,0,0,0,0,0,0,0,159,43,0,0,0,0,0,0,0,0,0,467,238,0,
  0,0,0,0,0,0,0,0,164,516,0,0,0,0,0,0,0,0,0,286,67,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,0,1]
def selected : Array ℕ := #[1,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,
  55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,
  87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,
  119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,795,797,799,801,803,805,806,807,808,809,810,811,812,813,13,814,815,
  816,817,818,819,820,821,822,823,824,14,825,826,827,828,829,830,831,832,833,834,835,15,836,837,838,839,840,841,842,843,844,845,
  846,16,847,848,849,850,851,852,853,854,855,856,857,17,858,859,860,861,862,863,864,865,866,867,868,18,869,870,871,872,873,874,
  875,876,877,878,879,19,880,881,882,883,884,885,886,887,888,889,890,20,891,892,893,794,894,895,796,896,897,798,898,899,800,900,
  901,21,802,0,902,903,904,905,906,907,908,909,910,911,912,22,913,914,749,760,771,782,793,1530,1541,1552,1563,1574,1521,1532,1543,1554,
  1565,188,144,155,166,177,199,210,221,1542,232,243,254,1520,1531,1553,1564,276,1523,1534,1545,1556,1567,265,287,298,309,320,331,342,353,364,
  375,1522,1533,1544,1555,1566,740,751,762,773,784,742,753,764,775,786,744,755,766,777,788,746,757,768,779,790,748,759,770,781,792,1525,
  1536,1547,1558,1569,1527,1538,1549,1560,1571,1529,1540,1551,1562,1573,386,397,452,408,419,430,441,463,474,485,496,1524,1535,1546,1557,1568,507,518,
  529,617,540,551,562,573,584,595,606,1526,1537,1548,1559,1570,628,639,650,661,672,683,694,705,1539,716,727,738,1528,1550,1561,1572,739,750,
  761,772,783,925,936,947,958,969,980,991,1002,1013,1024,1035,741,752,763,774,785,1046,1057,1068,1079,1090,1101,1112,1123,1134,1145,1156,743,754,
  765,776,787,1167,1178,1189,1200,1211,1222,1233,1244,1255,1266,1277,745,756,767,778,789,1288,1299,1310,1321,1332,1343,1354,1365,1376,1387,1398,747,758,
  769,780,791,1409,1420,1431,1442,1453,1464,1475,1486,1497,1508,1519,266,267,268,269,270,271,272,273,274,275,2,918,929,940,951,962,973,984,
  995,1006,1017,1028,255,277,288,299,310,321,332,343,354,365,1039,1050,1061,1072,1116,1083,1149,1094,1105,1127,1138,257,258,1160,1171,1182,1193,1204,
  1215,1226,1237,1248,1259,1270,259,281,292,303,314,325,336,347,358,369,1281,1292,1303,1314,1325,1336,1358,1347,1369,1380,1391,261,283,294,305,338,
  316,327,349,360,371,1402,1413,1424,1501,1435,1446,1457,1479,1468,1490,1512,263,285,296,307,318,329,340,351,362,373,178,179,180,181,182,183,
  184,185,186,187,134,145,156,167,200,189,211,222,233,244,135,146,157,168,190,201,212,223,234,245,136,147,158,169,191,202,213,224,
  235,246,137,148,159,170,192,203,214,225,236,247,138,149,160,171,193,204,215,226,237,248,139,150,161,172,194,205,216,227,238,249,
  140,151,162,173,195,206,217,228,239,250,141,152,163,174,196,207,218,229,240,251,142,153,164,175,197,208,219,230,241,252,143,154,
  165,176,198,209,220,231,242,253,256,983,333,278,289,300,311,322,1005,344,355,366,917,928,939,950,961,972,994,1016,1027,260,282,293,
  304,315,326,337,348,359,370,1159,1170,1181,1192,1203,1214,1225,1236,1247,1258,1269,262,1324,284,372,1346,295,1291,306,317,328,339,350,361,1280,
  1302,1313,1335,1357,1368,1379,1390,264,286,297,308,319,330,341,352,363,374,1467,1401,1412,1423,1434,1445,1456,1478,1489,1500,1511,1399,1400,1410,1411,
  1421,1422,1432,1433,1443,1444,1454,1455,1465,1466,1476,1477,1487,1488,1498,1499,1509,1510,3,376,387,398,409,420,431,442,453,464,475,486,377,432,
  388,399,410,421,443,454,465,476,487,378,389,400,411,422,433,444,455,466,477,488,379,434,390,401,412,423,445,456,467,478,489,380,
  391,402,413,424,435,446,457,468,479,490,381,436,392,403,414,425,447,458,469,480,491,382,393,404,415,426,437,448,459,470,481,492,
  383,438,394,405,416,427,449,460,471,482,493,1282,1283,1293,1326,1294,1304,1305,1315,1316,1327,1337,1338,1348,1349,1359,1360,1370,1371,1381,1382,1392,
  1393,384,395,406,417,428,439,450,461,472,483,494,385,440,396,407,418,429,451,462,473,484,495,497,508,519,530,541,552,563,574,585,
  596,607,498,509,520,531,542,553,564,575,586,597,608,499,510,521,532,543,554,565,576,587,598,609,500,511,522,533,544,555,566,577,
  588,599,610,501,512,523,534,545,556,567,578,589,600,611,502,513,524,535,546,557,568,579,590,601,612,503,514,525,536,547,558,569,
  580,591,602,613,504,515,526,537,548,559,570,581,592,603,614,505,516,527,538,549,560,571,582,593,604,615,506,517,528,539,550,561,
  572,583,594,605,616,618,629,640,651,662,673,684,695,706,717,728,619,630,641,652,663,718,674,685,696,707,729,620,631,664,642,653,
  675,686,697,708,719,730,621,632,643,654,665,731,709,676,687,698,720,622,633,644,655,666,677,688,699,710,732,721,623,634,645,656,
  711,700,667,678,689,722,733,624,635,646,657,668,701,679,690,712,723,734,625,636,647,658,669,735,713,680,691,702,724,626,637,648,
  659,670,703,681,692,714,725,736,627,638,649,660,671,737,715,682,693,704,726,915,916,926,927,937,938,948,949,959,960,970,971,981,
  982,1025,992,993,1003,1004,1014,1015,1026,919,920,930,931,941,942,952,953,963,964,974,975,985,986,996,997,1007,1008,1018,1019,1029,1030,921,
  922,932,976,933,977,943,944,954,955,965,966,987,988,998,999,1009,1010,1020,1021,1031,1032,923,924,934,935,945,946,956,957,967,968,978,
  979,989,990,1000,1001,1011,1012,1022,1023,1033,1034,4,1036,1037,1091,1047,1103,1136,1048,1058,1059,1069,1070,1080,1081,1092,1102,1113,1114,1124,1125,1135,
  1146,1147,5,1040,1073,1151,1041,1051,1140,1052,1062,1063,1074,1084,1085,1095,1096,1106,1117,1107,1118,1128,1129,1139,1150,6,7,8,9,10,11,12,
  1042,1043,1053,1054,1064,1065,1075,1076,1086,1087,1097,1098,1108,1109,1119,1120,1130,1131,1141,1142,1152,1153,1044,1045,1055,1056,1066,1067,1077,1078,1088,1089,
  1099,1100,1110,1111,1121,1122,1132,1133,1143,1144,1154,1155,1157,1158,1168,1169,1179,1180,1190,1191,1201,1202,1212,1213,1223,1224,1234,1235,1245,1246,1256,1257,
  1267,1268,1161,1162,1172,1173,1183,1184,1194,1195,1205,1206,1216,1217,1227,1228,1238,1239,1249,1250,1260,1261,1271,1272,1163,1164,1174,1175,1185,1186,1196,1197,
  1207,1208,1218,1219,1229,1230,1240,1241,1251,1252,1262,1263,1273,1274,1165,1166,1176,1177,1187,1188,1198,1199,1209,1210,1220,1221,1231,1232,1242,1243,1253,1254,
  1264,1265,1275,1276,1278,1279,1289,1290,1300,1301,1311,1312,1322,1323,1333,1334,1344,1345,1355,1356,1366,1367,1377,1378,1388,1389,1284,1285,1295,1296,1306,1307,
  1317,1318,1328,1329,1339,1340,1350,1351,1361,1362,1372,1373,1383,1384,1394,1395,1286,1287,1297,1298,1308,1309,1319,1363,1320,1330,1331,1341,1342,1352,1353,1364,
  1374,1375,1385,1386,1396,1397,1403,1404,1414,1415,1425,1426,1436,1437,1447,1448,1458,1459,1469,1470,1480,1481,1491,1492,1502,1503,1513,1514,1405,1406,1416,1417,
  1427,1428,1438,1439,1449,1450,1460,1461,1471,1472,1482,1483,1493,1494,1504,1505,1515,1516,1407,1408,1418,1419,1429,1430,1440,1441,1451,1452,1462,1463,1473,1474,
  1484,1485,1495,1496,1506,1507,1517,1518,313,279,302,367,280,290,291,301,312,323,324,334,335,345,346,356,357,368,1038,1049,1060,1071,1082,1093,
  1104,1115,1126,1137,1148]
def rowOrder : Array ℕ := #[241,121,132,143,154,165,176,187,198,209,220,231,122,133,144,155,166,177,188,199,210,221,232,123,134,145,156,167,178,189,200,211,
  222,233,124,135,146,157,168,179,190,201,212,223,234,125,136,147,158,169,180,191,202,213,224,235,126,137,148,159,170,181,192,203,
  214,225,236,127,138,149,160,171,182,193,204,215,226,237,128,139,150,161,172,183,194,205,216,227,238,129,140,151,162,173,184,195,
  206,217,228,239,130,141,152,163,174,185,196,207,218,229,240,111,113,115,117,119,0,1,2,3,4,5,6,7,8,10,9,131,
  11,12,13,14,15,16,17,18,19,21,20,142,22,23,24,25,26,27,28,29,30,32,31,153,33,34,35,36,37,38,39,40,
  41,43,42,164,44,45,46,47,48,49,50,51,52,54,53,175,55,56,57,58,59,60,61,62,63,65,64,186,66,67,68,69,
  70,71,72,73,74,76,75,197,77,78,79,80,81,82,83,84,85,87,86,208,88,110,89,90,112,91,92,114,93,94,116,95,
  96,98,118,120,97,219,99,100,101,102,103,104,105,106,107,109,108,230,362,483,604,725,846,967,1088,1209,1330,1451,837,353,474,595,
  716,958,1079,1200,1321,1442,1563,352,473,594,1078,715,836,957,1199,1320,1441,355,476,597,718,839,960,1323,1081,1202,1444,1565,354,475,596,717,
  838,959,1080,1201,1322,1443,263,384,505,626,747,285,406,527,648,769,307,428,549,670,791,329,450,571,692,813,351,472,593,714,835,357,
  478,599,720,841,359,480,601,722,843,361,482,603,724,845,962,1083,1204,1325,1446,1567,356,477,598,719,840,961,1082,1203,1324,1445,964,1085,
  1206,1327,1448,1569,358,479,600,721,842,963,1084,1205,1326,1447,966,1087,1208,1329,1450,1571,360,481,602,1328,723,844,965,1086,1207,1449,252,373,
  494,615,736,868,989,1110,1231,1352,1473,857,978,1099,1220,1341,274,395,516,637,758,890,1011,1132,1253,1374,1495,879,1000,1121,1242,1363,296,417,
  538,659,780,912,1033,1154,1275,1396,1517,901,1022,1143,1506,1264,318,439,560,681,802,934,1055,1176,1297,1418,1539,923,1044,1165,1286,1407,340,461,
  582,703,824,956,1077,1198,1319,1440,1561,945,1066,1187,1308,1429,245,256,267,278,289,300,311,322,333,344,1572,366,487,608,729,850,971,1092,
  1213,1334,1455,377,498,619,740,861,982,1103,1224,1345,1466,365,388,509,630,751,872,993,1114,1235,1356,1477,1004,1246,399,410,531,652,773,894,
  1015,1136,1257,1378,1499,421,542,663,784,905,1026,1147,1268,1389,1510,409,432,553,674,795,916,1037,1158,1279,1400,1521,443,564,685,806,927,1048,
  1169,1290,1411,1532,431,454,575,696,817,938,1059,1180,1301,1422,1543,465,586,707,828,949,1070,1191,1312,1433,1554,453,243,253,265,275,287,297,
  309,319,331,341,364,1211,485,606,727,848,969,1090,1332,1453,374,1221,495,616,737,1342,858,979,1100,1463,386,507,628,749,870,991,1112,1233,
  1354,1475,396,517,638,759,880,1001,1122,1243,1364,1485,408,529,650,771,892,1013,1134,1255,1497,1376,418,539,660,781,902,1023,1144,1265,1507,1386,
  430,551,672,793,914,1035,1156,1277,1398,1519,440,561,682,803,924,1045,1166,1287,1408,1529,452,573,694,815,936,1057,1178,1299,1420,1541,462,583,
  704,825,946,1067,1188,1309,1430,1551,255,376,1465,618,497,739,860,981,1102,1223,1344,486,607,728,849,970,1091,1212,1333,244,1454,299,420,541,
  662,783,904,1025,1146,1267,1388,1509,1377,530,651,772,893,1014,1135,1256,288,1498,321,442,1047,563,684,805,926,1168,1289,1410,1531,552,673,794,
  915,1036,1157,1278,1399,310,1520,343,464,585,706,827,948,1069,1190,1311,1432,1553,574,695,816,937,1058,1179,1300,1421,332,1542,342,463,584,705,
  947,826,1068,1189,1310,1431,1552,451,572,693,814,935,1056,1177,1298,1419,330,1540,1562,247,368,489,610,731,852,973,1094,1215,1336,1457,257,378,
  499,620,741,862,983,1104,1225,1346,1467,269,390,511,632,995,753,874,1116,1237,1358,1479,279,400,521,642,763,884,1005,1126,1247,1368,1489,291,
  412,533,654,775,896,1017,1501,1138,1259,1380,301,422,543,664,785,906,1027,1511,1148,1269,1390,313,434,555,676,797,918,1039,1160,1281,1402,1523,
  323,444,565,686,807,928,1049,1170,1291,1412,1533,808,324,445,1050,566,687,929,1171,1292,1413,1534,554,675,796,917,1038,1159,1280,1401,312,433,
  1522,335,456,577,698,819,940,1061,1182,1303,1424,1545,345,466,587,708,829,950,1071,1192,1313,1434,1555,249,370,491,612,733,854,975,1096,1217,
  1338,1459,259,380,501,622,743,864,985,1106,1227,1348,1469,271,392,513,634,755,1481,876,997,1118,1239,1360,281,402,523,644,765,1491,886,1007,
  1128,1249,1370,293,414,535,656,777,898,1019,1140,1261,1382,1503,303,424,545,666,787,908,1029,1150,1271,1392,1513,315,1162,436,557,678,799,920,
  1041,1283,1404,1525,325,1172,446,567,688,809,930,1051,1293,1414,1535,337,458,579,700,821,942,1063,1184,1426,1305,1547,347,468,589,710,831,952,
  1073,1194,1436,1315,1557,251,372,493,614,977,735,856,1098,1219,1340,1461,261,382,503,624,987,745,866,1108,1229,1350,1471,273,515,999,394,636,
  757,878,1120,1241,1362,1483,283,525,404,646,767,888,1009,1130,1251,1372,1493,295,416,537,900,658,1505,779,1021,1142,1263,1384,305,426,547,910,
  668,789,1515,1031,1152,1273,1394,317,438,559,680,801,922,1043,1164,1285,1406,1527,327,448,569,690,811,932,1053,1295,1174,1416,1537,339,460,581,
  702,823,944,1065,1186,1307,1428,1549,349,470,591,712,833,954,1075,1196,1317,1438,1559,254,375,496,617,859,738,980,1101,1222,1343,1464,484,605,
  847,726,968,1089,1210,1331,242,363,1452,258,379,500,621,742,863,984,1105,1226,1347,1468,488,609,730,851,972,1093,1214,1335,246,367,1456,260,
  381,502,623,744,865,986,1107,1228,1470,1349,490,611,732,1216,853,974,1095,1337,248,369,1458,262,383,867,504,625,746,988,1109,1230,1351,1472,
  492,613,734,855,976,1097,1218,1339,250,371,1460,1564,276,397,518,1002,639,760,881,1123,1244,1365,1486,627,869,990,748,1111,1232,1353,264,385,
  506,1474,1566,280,1357,401,522,643,764,885,1006,1127,1248,1369,1490,752,873,994,1115,1236,268,389,510,631,1478,1568,1570,1462,1484,1385,1528,1550,
  270,282,633,403,1238,524,391,645,512,766,754,887,1129,1008,1250,1371,875,1492,996,1117,1359,1480,272,1482,393,284,514,405,635,756,877,526,
  998,647,1119,768,1240,889,1361,1010,1131,1252,1373,1494,286,1012,407,298,903,419,528,1508,649,540,770,891,1133,661,1254,782,1375,1024,1496,1145,
  1266,1387,290,302,907,1512,411,423,532,544,1137,665,653,786,774,1028,895,1149,1016,1270,1258,1391,1379,1500,292,304,413,425,909,546,534,667,
  655,788,776,1030,897,1151,1018,1272,1139,1393,1260,1514,1381,1502,294,306,415,536,657,427,778,548,1274,1504,899,669,1020,790,1141,1383,1262,911,
  1032,1153,1395,1516,308,320,429,441,550,562,671,683,792,804,913,925,1034,1046,1155,1167,1276,1288,1397,1409,1518,1530,314,326,435,1040,556,447,
  677,568,798,689,919,810,1161,931,1282,1052,1403,1173,1524,1294,1415,1536,316,328,437,449,558,921,679,1054,1526,800,570,1042,1284,1163,691,812,
  1405,933,1175,1296,1417,1538,334,346,1193,467,455,1072,1435,588,576,709,697,830,818,951,939,1314,1060,1556,1181,1302,1423,1544,336,348,941,469,
  457,590,578,711,699,832,820,953,1062,1304,1183,1074,1425,1195,1546,1316,1558,1437,338,350,459,471,1185,592,580,1439,701,713,822,834,943,955,
  1064,1076,1306,1197,1427,1318,1548,1560,520,641,762,883,1125,1367,1488,508,871,266,277,387,398,1476,519,750,640,761,629,882,992,1003,1113,1124,
  1234,1245,1355,1366,1487]
def rowInverse : Array ℕ := #[116,117,118,119,120,121,122,123,124,126,125,128,129,130,131,132,133,134,135,136,138,137,140,141,142,143,144,145,146,147,148,150,
  149,152,153,154,155,156,157,158,159,160,162,161,164,165,166,167,168,169,170,171,172,174,173,176,177,178,179,180,181,182,183,184,
  186,185,188,189,190,191,192,193,194,195,196,198,197,200,201,202,203,204,205,206,207,208,210,209,212,214,215,217,218,220,221,223,
  224,228,225,230,231,232,233,234,235,236,237,238,240,239,213,111,216,112,219,113,222,114,226,115,227,1,12,23,34,45,56,67,
  78,89,100,127,2,13,24,35,46,57,68,79,90,101,139,3,14,25,36,47,58,69,80,91,102,151,4,15,26,37,48,59,
  70,81,92,103,163,5,16,27,38,49,60,71,82,93,104,175,6,17,28,39,50,61,72,83,94,105,187,7,18,29,40,51,
  62,73,84,95,106,199,8,19,30,41,52,63,74,85,96,107,211,9,20,31,42,53,64,75,86,97,108,229,10,21,32,43,
  54,65,76,87,98,109,241,11,22,33,44,55,66,77,88,99,110,0,1158,570,699,462,1180,787,1202,919,1224,1029,382,571,1139,680,
  463,798,1161,930,1183,1040,1205,294,1246,572,1553,464,1268,809,1280,941,1302,1051,398,573,1228,1554,465,820,1251,952,1281,1062,1305,299,1324,574,
  720,466,1346,831,1368,963,1390,1073,414,575,1327,701,467,842,1347,974,1369,1084,1391,304,1412,576,741,468,894,853,1434,985,1456,1095,430,577,
  1413,722,469,864,876,996,1435,1106,1457,309,784,578,762,470,1478,897,1500,1007,1522,1117,446,579,764,743,471,908,1479,1018,1501,1128,1523,314,
  263,253,284,273,340,319,356,324,372,329,242,1159,580,493,473,1181,788,1203,920,1225,1030,383,590,1140,681,483,799,1162,931,1184,1041,1206,
  295,1247,600,1555,494,1269,810,1286,942,1304,1054,399,610,1229,1556,506,821,1253,953,1283,1064,1307,300,1326,620,527,507,1350,832,1370,964,1392,
  1074,415,630,1329,702,517,843,1351,975,1371,1085,1395,305,1414,640,548,528,895,854,1436,987,1458,1096,431,650,1415,723,538,865,877,998,1439,
  1107,1459,310,775,660,569,549,1482,898,1504,1008,1524,1118,447,670,765,744,559,909,1481,1019,1503,1129,1525,315,264,254,285,274,341,320,357,
  325,373,330,243,1150,582,691,474,1172,789,1194,921,1216,1031,384,592,1141,684,484,800,1163,932,1185,1042,1208,296,1248,601,1551,495,1270,811,
  1288,943,1306,1052,400,611,1230,1558,1544,822,1254,954,1285,1063,1311,301,1330,621,713,508,1352,833,1374,965,1393,1075,416,631,1333,703,518,844,
  1353,976,1373,1086,1397,306,1416,641,733,529,886,855,1438,988,1460,1097,432,651,1417,725,539,866,879,999,1441,1108,1466,311,776,661,754,550,
  1486,899,1506,1009,1528,1119,448,671,766,745,560,910,1485,1020,1505,1130,1527,316,265,255,286,275,342,321,358,326,374,331,244,1151,583,692,
  475,1173,790,1195,922,1217,1032,385,593,1142,683,485,801,1164,933,1186,1043,1209,297,1239,602,1562,496,1271,812,1282,944,1308,1055,401,612,1232,
  1560,1545,823,1255,955,1287,1065,1313,302,1332,622,714,509,1356,834,1376,966,1394,1077,417,632,1337,704,519,845,1355,977,1375,1088,1401,307,1418,
  642,734,530,887,856,1440,989,1462,1098,433,652,1419,726,540,867,880,1000,1443,1109,1470,312,777,662,755,551,1488,900,1508,1010,1530,1120,449,
  672,767,746,561,911,1487,1021,1507,1131,1531,317,267,256,287,276,343,322,359,327,376,332,245,1153,584,693,476,1174,791,1196,923,1218,1034,
  386,594,1144,685,486,802,1165,934,1187,1045,1210,298,1242,603,1559,497,1263,814,1290,945,1309,1056,402,613,1233,1561,1546,824,1256,956,1289,1066,
  1315,303,1334,623,715,510,1358,835,1378,967,1396,1079,418,633,1339,705,520,846,1357,978,1377,1089,1403,308,1420,643,735,531,888,857,1442,990,
  1465,1099,434,653,1421,727,541,868,875,1001,1445,1110,1471,313,778,663,756,552,1490,901,1510,1011,1532,1121,450,673,769,747,562,912,1489,1022,
  1509,1132,1533,318,268,252,288,277,344,323,360,328,377,333,246,1152,585,694,477,1175,792,1198,924,1219,1035,393,596,1143,686,487,803,1166,
  935,1188,1046,1207,387,1240,604,1552,498,1264,815,1296,947,1310,1057,409,614,1234,1563,1547,825,1257,958,1291,1067,1317,403,1335,624,716,511,1360,
  836,1380,968,1400,1076,425,634,1328,706,521,847,1348,979,1372,1087,1407,419,1422,644,736,532,889,858,1444,991,1461,1100,441,654,1423,728,542,
  869,881,1002,1447,1111,1473,435,779,664,757,553,1492,902,1502,1012,1534,1122,457,674,768,748,563,913,1491,1023,1511,1133,1535,451,269,257,289,
  278,345,334,361,350,378,366,247,1154,586,695,478,1176,793,1199,925,1220,1033,394,597,1145,687,488,804,1167,936,1189,1044,1211,388,1241,605,
  1564,499,1265,813,1298,948,1312,1053,410,615,1231,1565,504,826,1258,959,1293,1068,1319,404,1325,625,717,512,1362,837,1382,969,1402,1080,426,635,
  1341,707,522,848,1359,980,1379,1091,1408,420,1424,645,737,533,890,859,1437,992,1467,1101,442,655,1425,724,543,870,878,1003,1449,1112,1463,436,
  780,665,758,554,1494,903,1512,1013,1536,1123,458,675,770,749,564,914,1483,1024,1515,1134,1537,452,266,258,290,280,346,335,362,351,379,367,
  248,1155,587,696,479,1177,794,1200,926,1221,1036,395,598,1146,688,489,805,1168,937,1190,1047,1212,389,1243,606,1566,500,1266,816,1299,949,1314,
  1058,411,616,1235,1567,1548,827,1259,960,1292,1069,1320,405,1336,626,718,513,1354,839,1384,970,1404,1081,427,636,1343,708,523,850,1361,981,1381,
  1092,1409,421,1426,646,738,534,891,860,1446,986,1469,1102,443,656,1427,729,544,871,882,997,1451,1114,1474,437,781,666,759,555,1496,904,1514,
  1014,1526,1124,459,676,771,750,565,915,1480,1025,1517,1135,1539,453,270,259,291,281,347,336,363,352,380,368,249,1156,581,697,480,1178,795,
  1197,927,1222,1037,396,591,1147,689,490,806,1169,938,1191,1048,1213,390,1244,607,1568,501,1267,817,1284,950,1316,1059,412,617,1236,1569,505,828,
  1260,961,1294,1070,1321,406,1338,627,719,514,1364,840,1386,971,1406,1082,429,637,1344,709,524,851,1363,982,1383,1093,1398,422,1428,647,739,535,
  892,861,1448,993,1468,1103,444,657,1429,730,545,872,883,1004,1453,1113,1475,438,782,667,760,556,1497,905,1513,1016,1538,1125,460,677,772,751,
  566,916,1493,1027,1519,1136,1541,454,271,260,292,279,348,337,364,353,375,369,250,1157,588,698,481,1179,796,1201,928,1223,1038,397,595,1148,
  690,491,807,1170,939,1193,1049,1214,391,1245,608,1570,502,1252,818,1300,951,1318,1060,413,618,1237,1571,1549,829,1261,962,1295,1071,1322,407,1340,
  629,712,515,1366,841,1388,972,1405,1083,1277,639,1345,710,525,852,1365,983,1385,1094,1410,423,1430,648,740,536,893,862,1450,994,1472,1104,445,
  658,1431,731,546,873,884,1005,1454,1115,1476,439,783,668,761,557,1498,906,1516,1015,1540,1126,461,678,773,752,567,917,1484,1026,1521,1137,1529,
  455,272,261,293,282,349,338,365,354,381,370,251,1160,589,700,482,1182,797,1204,929,1226,1039,1275,599,1149,682,492,808,1171,940,1192,1050,
  1215,392,1249,609,1557,503,1272,819,1301,946,1303,1061,1276,619,1238,1572,1550,830,1262,957,1297,1072,1323,408,1342,628,721,516,1367,838,1389,973,
  1399,1078,428,638,1331,711,526,849,1349,984,1387,1090,1411,424,1432,649,742,537,896,863,1452,995,1464,1105,1278,659,1433,732,547,874,885,1006,
  1455,1116,1477,440,785,669,763,558,1499,907,1518,1017,1542,1127,1279,679,774,753,568,918,1495,1028,1520,1138,1543,456,786,262,1227,283,1250,339,
  1273,355,1274,371,472]

def xr (t : Fin 71) (i : Fin 13) : ℤ := xrData[t.val*13+i.val]?.getD 0
def xc (t : Fin 71) (i : Fin 13) : ℤ := xcData[t.val*13+i.val]?.getD 0
def y (t : Fin 71) (i : Fin 11) : ℤ := yData[t.val*11+i.val]?.getD 0
def z (t : Fin 71) (i : Fin 11) : ℤ := zData[t.val*11+i.val]?.getD 0
def rowCode : Row ≃ Fin 1573 :=
  ((Equiv.refl (Fin 13)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def colCode : Col ≃ Fin 1575 :=
  ((Equiv.refl (Fin 13)).sumCongr
    (((finProdFinEquiv : Fin 71 × Fin 11 ≃ Fin 781).sumCongr
      (finProdFinEquiv : Fin 71 × Fin 11 ≃ Fin 781)).trans finSumFinEquiv)).trans finSumFinEquiv
-- Same literal permutation and reverse permutation as above,
-- independently decoded against every original row. Packed blocks
-- avoid linear traversal of the 1573-entry arrays in each kernel check.
private def orderPacked : Array ℕ := #[945609933287631071666146685864339474500378522080245461553521541113812054035590664036717875249755652868337,
909756510858865908807550562222780763179569387164447756977146049717458715926656219295925467030938515359966,
873903088430100745948957993977322083652540732995744744162982530367354303660427248393667134417462867986646,
586832818391216562710220477427714036071431216673889488638981736369393803432670775011512583979811041888462,
179264922755548532590314617644204211293567677722068385315864061850344397844564846795507633002102529220619,
309233579059853058121989075954768880549127613385013579869094752990021259191651096276834064900299914565673,
425805322537775109403111550682411407359695669681524226971237218393180452164050307434777961696096759724102,
2666333377473695403810893923424086150561017072533398761702707630534160567679963944926904311248624524922976,
3213098069196865967351341618595502590279910801179304506249736748564841496661453017791970203189682032734924,
1601004863126876431367244088741513750392890673469720070667661157454475521880454336265588822791757011745606,
4862356144165906989094237856111895037671204231146093628721233347919655489255410636192232944068810232740318,
1671402312999599252843971565158426525774325569763038274332520797136982484469778868457084468594091198348470,
1868595997513954690032644789249194919907705762727122213936649445386287186518448538271939838626308591663598,
2065789820872163085754923478830615194250742127208615852323465701676874889333218359394015603712043760523802,
4893727245544893644175823122384383245347022007852470771280811584621628944665765413492268186485553446124102,
4006355040432955877167390730290828323093309378416459519624967890759491836030948940311806880089304120014013,
4696533422186685248526330027759566729873391750597518280149587760297889735260733236968876812303449263932407,
1331036411648102836755768670350005095947818636169976668543334271671927265932381955345148162306314598896785,
5525643815851879639558540510377179012979889950414979221174459608522687745210364282224137261529643453380917,
6211869963767756592953405828114047076876882083783850145515382052190045232227578627092397751529631850044746,
2612554525733014866439915636761499942027749513702065192506127419989355233727906380555615205103260190980526,
2424322776429150865666431739534605455986864285777253944663612788646190455986087139419697310687622151654080,
3558187260647300887906313676933850723086279451124079713358390022033228231910832829733049734006644745468566,
3159317935553715285389120444555099243351649851050776500234688995570014903825974859365143286488062729675667,
1693810705286253293026906215620834670790321312490847842216507216304432559283191903908733904862491816088499,
1306789717942390431819350165349985270806384503570086340550373124706548643328765641244453102768860429509107,
6825330378894616793182650037999005736058806363425872254254896557556557297361341014285941458754224706857372,
1940302865878820602084090872005162808608467304605815365576792232914691328900224217054121980001809127563587,
5453936970994349313841348242283763915955516020335880741231042221443379350500937834507580667144239252667890,
4512785407665687879717016184642848034564962378748076449653801567733031504526689579407909346796597033147706,
4122878663326442748031550820568671506481457329756564303182564680780569638979085839735985015156354037779560,
4266292353041503294230582981530718921305881892237875412736271801661558037703311361532611199874457483615249,
2849818156029888424967099543628635575905683231423420178899229397730115500123012964042698531160910119392305,
4077532312034702955246297968241637860181338131017039896632783375252463702910933598378083399054748670456565,
2603589888595688587838330855716736330423890317313941838868143212470272102378955400122257734549671492758172,
2711151331629108925796810794242650208117644097742629199347978957151928248423609478537507981668858356939454,
1167852295069987805366933241579269887046102521452660395543385070877186971833446741448542561493828500894543,
6596764810911238864907722539044985789057128391547515349118331832659591988460880634179548835849917965513085,
1725182331306229594851807620473841034814705588780313515247710805848653144575842287022750547679974050179564,
6946552299803934449351400928885982724061773063665128965588976626377257065267893132804090262611971919450618,
2358130495391028066250639836610319158564138231194192903568229140710090323599084633618304716058302387638542,
5132288681014045359408788537404881369411253562892430049010269993810119019237300264002224764072387289562086,
2988988061550820440399966623298494017032565481386936894868145017945359875446739390170446251307583102737650,
4083576708292882116697666864175716502516553425974329045309863941811327304134548706910551860239059763372687,
2003549021850122372414994289066391061878932705887569885217412563295637849582016596771314450228569962712072,
3638858094293887755612382217535796077991131096115112631403562247318714830429818617623586168744992578847397,
2102939142932156425447708155493992998259587633989480769748518677916037426362713184260098245614149807451517,
4279975926128509594075585545336818032569203752630921456138875950406384178551377924998911005480333104804297,
5037381662187419893670146452738360384379312705817405563295086190079514682424518096789570172238400371926056,
26171320184532178]
private def inversePacked : Array ℕ := #[672247292831829484959801708735231415952746079298846978426764899912411655937529149748763409411398221146228,
824626526473321464045044872704755617747461201282068734141334882784699343586665241776839974197435692269717,
999409772493789859956269558553278137210789390608510328395667982405910149210553187298796932785018690193594,
300248329569858140211423456359497727657997744062525737260252215903555208275706636666792651015279847350496,
264394907141092977362415790199205772970820449581523713754086433279749366297196322667196138576950214182990,
228541484712327838248697284078559832738053871308503428560168525905735040000727393803649771772424765999174,
192688062283621231346933328901387102413008670055221665327500268541366884432390046905852284803905375848510,
3048544737961108320546705397667749861667290739601484494372063497017186956678243983723576089861430788098102,
2574123203990597366509151718586736529216816479041130765106812021393791686830489752826545904828550752039375,
2585607120497272550880826896445447234010003590015891815625702757925066406088655321854707207310120934347472,
1409892086421196523674956257642830599117708297267427430992215164929270822214507169309015366414000933213573,
5404542511127483121757468828044400802644027561574324436158588400695174188915253029224259836966005851547911,
6237559335507033531070594087827272203011635356326597236557433124270724394781604810661041570246986524195111,
6448169181292587542449927509244991154703977280251656971914752577558235714953763635871845694696290987605042,
1599878030475630847195707035429026342538246733783527939867709103277550985502662712846174887277234488187987,
3635644309698634789223412956083793667816531608246494566037501940028979102565080707007731056008052312090949,
3781822872166309409649425004238811409431102931460311847996145563469103579332497863498015727760279236082952,
2465369109790535185489503062243981189161056974688963091769841040184342056170172287916759321769215715607881,
3101083119734494439955964042111190558071842764482228725189982429047923755296681146786620372030967263272398,
5520070070985573329570410015077575227358701212463144839904961279621140340853579978869942916480286836697563,
6352589071615401581927611048678099507613641428395993082073790019885481910662476949029719881683869117730328,
2013742133844587749242755815521260896883851025988020102158536392648051888124618507649181326675121739854466,
4634457184588394978472314690439973512225445750667786831604359905322561001506919256314878326102114535209632,
4777956178164317456176483500362570660612012044916341057042825868282195627087638857007637724360831367549314,
4437849520790844946321968715096684194319851415583825614003602559742657365566295071961785702469044619803939,
4581296043643984834942547974675877082498891730505486557535162580899321375003818915607229235588311963295161,
5224841621561510649996958804300643156387774889597818246862719579030184879728452040143328362959924707419621,
6093224148853094687062834494347660993018058652974160064642512270428307595941909229309541725293534658241447,
2429477139144318994415369061066810645457962632438235289528416364195135115285519711146482409922309070201668,
1295134871940875422049372514438083243198693062545586580866361870691019138854576970691054830173465073126245,
2712805931197863507549620801006220041435154170568253516840556285759070188382376834072737212207496736459030,
2845408745538931871976006954073043147683669865972912351231193576916880307138463010708272868960022305938972,
1956258551354076565883687802995406373055750773403702859617694247511129764351735184042796488765139146120509,
1644801983837787398104064676193558021125906161535486092043384781939155544554342748880247007934909567519500,
5888126271130519464808401963066421624380110766863802029093939370880627448177248399927025718632412476610808,
6188322124838677596221876201422703060279228838399673328425563283419002684038099439992061447476969097452578,
6783925951977513279345913216670793098324986479976315240383687950280865258181914576519225085035362315406404,
3563771234417012190660302750719374106812526693370867273790784306377960899468262949451121023871494837482486,
3710123530988996806835042288363889581466814752321466851263909266978072509569325070065153738475061198519469,
2398143944152454066848249647620872586423142244795651010313955181174492771739648752355487960373847981427948,
3365785883582374074730786885991872125383602803744348144430437855568167835548463584644137125512675048745852,
5143755766756520013081758175363356818850020034935082900406979913958045778608487024736140365325071036490294,
6003407532527768954597698834442821675111605015500817231540809266608418000822828948107610120607748871641778,
1995789117943586273030526757285344203197896608150768554294575758121347727822805316657303514749155816129141,
6851627950607362083914304429006070057201446184876141663739578082587603571435089608701894391195223852890770,
4706072165962097373899671498997143422384781489239836391505478284573229485315441646458701922002939792622023,
4361582255226294940660418282700697493910893260648870383155579804816420673647108673566854954078128378234047,
4508303071864946523468349081484153300869931078768864821849933517285982184085856129043038265818859052316023,
1521281301484619857750535942375200924707198449918857273673959225572076371915618721720088769902654146143663,
8306704022969593]

private def digitAt (A : Array ℕ) (i : Fin 1573) : Fin 1573 :=
  ⟨(((A[i.val / 32]?.getD 0) / 2048^(i.val % 32)) % 2048) % 1573,
    Nat.mod_lt _ (by decide)⟩

def forward (i : Fin 1573) : Fin 1573 := digitAt orderPacked i
def backward (i : Fin 1573) : Fin 1573 := digitAt inversePacked i

private def tileIndex (b : Fin 50) (j : Fin 32) : Fin 1573 :=
  ⟨(32*b.val+j.val)%1573,Nat.mod_lt _ (by decide)⟩

private theorem allTiles (P : Fin 1573 → Prop)
    (h : ∀ b : Fin 50, ∀ j : Fin 32,P (tileIndex b j)) :
    ∀ i : Fin 1573,P i := by
  intro i
  let b : Fin 50 := ⟨i.val/32,by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).mpr
    have hi := i.isLt
    omega⟩
  let j : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have he : tileIndex b j=i := by
    apply Fin.ext
    change (32*(i.val/32)+i.val%32)%1573=i.val
    rw [Nat.div_add_mod,Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using h b j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile0 : ∀ j : Fin 32,
    backward (forward (tileIndex 0 j))=tileIndex 0 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile1 : ∀ j : Fin 32,
    backward (forward (tileIndex 1 j))=tileIndex 1 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile2 : ∀ j : Fin 32,
    backward (forward (tileIndex 2 j))=tileIndex 2 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile3 : ∀ j : Fin 32,
    backward (forward (tileIndex 3 j))=tileIndex 3 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile4 : ∀ j : Fin 32,
    backward (forward (tileIndex 4 j))=tileIndex 4 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile5 : ∀ j : Fin 32,
    backward (forward (tileIndex 5 j))=tileIndex 5 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile6 : ∀ j : Fin 32,
    backward (forward (tileIndex 6 j))=tileIndex 6 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile7 : ∀ j : Fin 32,
    backward (forward (tileIndex 7 j))=tileIndex 7 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile8 : ∀ j : Fin 32,
    backward (forward (tileIndex 8 j))=tileIndex 8 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile9 : ∀ j : Fin 32,
    backward (forward (tileIndex 9 j))=tileIndex 9 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile10 : ∀ j : Fin 32,
    backward (forward (tileIndex 10 j))=tileIndex 10 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile11 : ∀ j : Fin 32,
    backward (forward (tileIndex 11 j))=tileIndex 11 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile12 : ∀ j : Fin 32,
    backward (forward (tileIndex 12 j))=tileIndex 12 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile13 : ∀ j : Fin 32,
    backward (forward (tileIndex 13 j))=tileIndex 13 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile14 : ∀ j : Fin 32,
    backward (forward (tileIndex 14 j))=tileIndex 14 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile15 : ∀ j : Fin 32,
    backward (forward (tileIndex 15 j))=tileIndex 15 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile16 : ∀ j : Fin 32,
    backward (forward (tileIndex 16 j))=tileIndex 16 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile17 : ∀ j : Fin 32,
    backward (forward (tileIndex 17 j))=tileIndex 17 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile18 : ∀ j : Fin 32,
    backward (forward (tileIndex 18 j))=tileIndex 18 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile19 : ∀ j : Fin 32,
    backward (forward (tileIndex 19 j))=tileIndex 19 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile20 : ∀ j : Fin 32,
    backward (forward (tileIndex 20 j))=tileIndex 20 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile21 : ∀ j : Fin 32,
    backward (forward (tileIndex 21 j))=tileIndex 21 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile22 : ∀ j : Fin 32,
    backward (forward (tileIndex 22 j))=tileIndex 22 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile23 : ∀ j : Fin 32,
    backward (forward (tileIndex 23 j))=tileIndex 23 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile24 : ∀ j : Fin 32,
    backward (forward (tileIndex 24 j))=tileIndex 24 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile25 : ∀ j : Fin 32,
    backward (forward (tileIndex 25 j))=tileIndex 25 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile26 : ∀ j : Fin 32,
    backward (forward (tileIndex 26 j))=tileIndex 26 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile27 : ∀ j : Fin 32,
    backward (forward (tileIndex 27 j))=tileIndex 27 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile28 : ∀ j : Fin 32,
    backward (forward (tileIndex 28 j))=tileIndex 28 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile29 : ∀ j : Fin 32,
    backward (forward (tileIndex 29 j))=tileIndex 29 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile30 : ∀ j : Fin 32,
    backward (forward (tileIndex 30 j))=tileIndex 30 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile31 : ∀ j : Fin 32,
    backward (forward (tileIndex 31 j))=tileIndex 31 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile32 : ∀ j : Fin 32,
    backward (forward (tileIndex 32 j))=tileIndex 32 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile33 : ∀ j : Fin 32,
    backward (forward (tileIndex 33 j))=tileIndex 33 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile34 : ∀ j : Fin 32,
    backward (forward (tileIndex 34 j))=tileIndex 34 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile35 : ∀ j : Fin 32,
    backward (forward (tileIndex 35 j))=tileIndex 35 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile36 : ∀ j : Fin 32,
    backward (forward (tileIndex 36 j))=tileIndex 36 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile37 : ∀ j : Fin 32,
    backward (forward (tileIndex 37 j))=tileIndex 37 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile38 : ∀ j : Fin 32,
    backward (forward (tileIndex 38 j))=tileIndex 38 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile39 : ∀ j : Fin 32,
    backward (forward (tileIndex 39 j))=tileIndex 39 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile40 : ∀ j : Fin 32,
    backward (forward (tileIndex 40 j))=tileIndex 40 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile41 : ∀ j : Fin 32,
    backward (forward (tileIndex 41 j))=tileIndex 41 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile42 : ∀ j : Fin 32,
    backward (forward (tileIndex 42 j))=tileIndex 42 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile43 : ∀ j : Fin 32,
    backward (forward (tileIndex 43 j))=tileIndex 43 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile44 : ∀ j : Fin 32,
    backward (forward (tileIndex 44 j))=tileIndex 44 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile45 : ∀ j : Fin 32,
    backward (forward (tileIndex 45 j))=tileIndex 45 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile46 : ∀ j : Fin 32,
    backward (forward (tileIndex 46 j))=tileIndex 46 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile47 : ∀ j : Fin 32,
    backward (forward (tileIndex 47 j))=tileIndex 47 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile48 : ∀ j : Fin 32,
    backward (forward (tileIndex 48 j))=tileIndex 48 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem invTile49 : ∀ j : Fin 32,
    backward (forward (tileIndex 49 j))=tileIndex 49 j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leftInv : ∀ i : Fin 1573,backward (forward i)=i := by
  apply allTiles
  intro b
  fin_cases b
  · exact invTile0
  · exact invTile1
  · exact invTile2
  · exact invTile3
  · exact invTile4
  · exact invTile5
  · exact invTile6
  · exact invTile7
  · exact invTile8
  · exact invTile9
  · exact invTile10
  · exact invTile11
  · exact invTile12
  · exact invTile13
  · exact invTile14
  · exact invTile15
  · exact invTile16
  · exact invTile17
  · exact invTile18
  · exact invTile19
  · exact invTile20
  · exact invTile21
  · exact invTile22
  · exact invTile23
  · exact invTile24
  · exact invTile25
  · exact invTile26
  · exact invTile27
  · exact invTile28
  · exact invTile29
  · exact invTile30
  · exact invTile31
  · exact invTile32
  · exact invTile33
  · exact invTile34
  · exact invTile35
  · exact invTile36
  · exact invTile37
  · exact invTile38
  · exact invTile39
  · exact invTile40
  · exact invTile41
  · exact invTile42
  · exact invTile43
  · exact invTile44
  · exact invTile45
  · exact invTile46
  · exact invTile47
  · exact invTile48
  · exact invTile49

-- On a finite set a left inverse of an endomap is a right inverse.
-- Thus a second expensive exhaustive table replay is unnecessary.
theorem rightInv : ∀ i : Fin 1573,forward (backward i)=i :=
  Function.LeftInverse.rightInverse_of_card_le
    (f:=backward) (g:=forward) leftInv le_rfl
def rowAt' : Fin 1573 ≃ Row :=
  (Equiv.mk forward backward leftInv rightInv).trans rowCode.symm
def colAt' (i : Fin 1573) : Col :=
  colCode.symm ⟨(selected[i.val]?.getD 0)%1575,Nat.mod_lt _ (by decide)⟩
def minor : Matrix (Fin 1573) (Fin 1573) ℤ :=
  (cellMatrix 0 xr xc y z).submatrix rowAt' colAt'
end ResearchVerification.Friedland.SquareH2.GridAnchor11

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor11

open Matrix DistinguishedGrid
open scoped Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : TransposeMinor1009.check minor=true := by
  decide +kernel

end ResearchVerification.Friedland.SquareH2.GridAnchor11

end

section

namespace ResearchVerification.Friedland.SquareH2.GridAnchor11

open Matrix DistinguishedGrid
open scoped Nat

private theorem center : ∀ i : Fin 13,xr 0 i=xc 0 i := by
  decide +kernel

private theorem entry_eq (q : Row) (c : Col) :
    cellMatrix 0 (fun t i => (xr t i : ℂ)) (fun t i => (xc t i : ℂ))
      (fun t i => (y t i : ℂ)) (fun t i => (z t i : ℂ)) q c =
      (cellMatrix 0 xr xc y z q c : ℂ) := by
  rcases c with i|⟨t,j⟩|⟨t,k⟩
  · by_cases h : i=q.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [cellMatrix,h,Int.cast_mul]

theorem witness : Witness (A:=Fin 13) (B:=Fin 11) (0 : Fin 71) := by
  refine ⟨fun t i => (xr t i : ℂ),fun t i => (xc t i : ℂ),
    fun t i => (y t i : ℂ),fun t i => (z t i : ℂ),?_,?_⟩
  · funext i
    exact_mod_cast center i
  · exact TransposeMinor1009.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) checked

theorem square : SquareWidthAnchors.BoundedSquare 13 781 :=
  DistinguishedGrid.bounded 13 11 71 781 0 (by decide) (by decide) witness


end ResearchVerification.Friedland.SquareH2.GridAnchor11

end

end

section

/-! Common-core heads with no marks. Split the joint matrix by first-axis
label at X_t=e_t. This specialization is only for the local matrix. -/
namespace ResearchVerification.Friedland.SquareH2.PureSlices
open Matrix LiteralParameterGlue
noncomputable section
variable {a q h : ℕ} {R : Type} [CommRing R]
abbrev Side (h : ℕ) := (Fin 2 × LA h) ⊕ (Fin h × Fin 2)
abbrev Cell (q h : ℕ) := (Fin h × Fin h) ⊕ (Fin q × Side h)
abbrev Test (a q h : ℕ) := Fin q × (Fin a ⊕ LA h ⊕ LA h)
abbrev YZ (a q h : ℕ) := Fin q × Fin a × Bool × LA h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def source (v : YZ a q h → R) : Data R a q h 0 where
  x := Sum.elim (fun p i => if p.2=i then 1 else 0) Fin.elim0
  y := Sum.elim (fun p u => v (p.1,p.2,false,u)) Fin.elim0
  z := Sum.elim (fun p u => v (p.1,p.2,true,u)) Fin.elim0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def idx : Fin a × Cell q h ≃ Fin (nc a h) ⊕ Fin q × Fin (nb a h) where
  toFun
    | (i,.inl p) => .inl (crCode (i,p))
    | (i,.inr (b,p)) => .inr (b,brCode (i,p))
  invFun
    | .inl j => ((crCode.symm j).1,.inl (crCode.symm j).2)
    | .inr (b,j) => ((brCode.symm j).1,.inr (b,(brCode.symm j).2))
  left_inv := by rintro ⟨i,p|⟨b,p⟩⟩ <;> simp
  right_inv := by rintro (j|⟨b,j⟩) <;> simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def pair : Cell q h → Axis q h × Axis q h
  | .inl (u,w) => (.inr u,.inr w)
  | .inr (b,.inl (u,w)) => (.inl (b,u),axisAt b w)
  | .inr (b,.inr (u,w)) => (.inr u,.inl (b,w))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pair_inj : Function.Injective (pair (q:=q) (h:=h)) := by
  rintro (⟨u,w⟩|⟨b,⟨j,k|k⟩|⟨j,k⟩⟩) (⟨v,z⟩|⟨c,⟨l,m|m⟩|⟨l,m⟩⟩) <;>
    simp [pair,axisAt] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def testEq (i : Fin a) : Fin a ⊕ LA h ⊕ LA h → LE a h 0
  | .inl t => .inl (t,.inl i)
  | .inr u => .inl (i,.inr u)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def pick (i : Fin a) (r : Test a q h) : Fin (ns a h 0) ⊕ Fin q × Fin (nl a h 0) :=
  .inr (r.1,leCode (testEq i r.2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem read_entry (D : Data R a q h 0) (i j : Fin a) (r : Test a q h) (p : Cell q h) :
    jointMatrix D (pick i r) (idx (j,p)) =
    entry D (j,pair p) (localEq r.1 (testEq i r.2)) := by
  rcases r with ⟨b,u⟩
  rcases p with ⟨m,n⟩|⟨c,w⟩
  · change localMatrix D b (leCode (testEq i u)) (finSumFinEquiv (.inr (crCode (j,m,n)))) = _
    unfold localMatrix
    rw [localAt_core]
    simp [coreAt,pair]
  · by_cases hb : b=c
    · subst c
      change (if b=b then localMatrix D b (leCode (testEq i u)) (finSumFinEquiv (.inl (brCode (j,w)))) else 0) = _
      rw [if_pos rfl]
      unfold localMatrix
      rw [localAt_border]
      rcases w with ⟨m,n⟩|⟨m,n⟩ <;> simp [borderAt,localPartition,pair,axisAt]
    · simp only [jointMatrix,HeadCoreJointLift.joint,pick,idx]
      rcases w with ⟨m,n|n⟩|⟨m,n⟩ <;>
        rcases u with t|((t|t)|(t|t)) <;>
          simp [testEq,localEq,pair,axisAt,entry,Y,Z,hb]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem off (v : YZ a q h → R) (i j : Fin a) (r : Test a q h) (p : Cell q h)
    (hne : i≠j) : jointMatrix (source v) (pick i r) (idx (j,p))=0 := by
  rw [read_entry]
  rcases r with ⟨b,t|t|t⟩ <;> simp [testEq,localEq,entry,X,source,hne]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def slice (v : YZ a q h → R) (i : Fin a) : Matrix (Test a q h) (Cell q h) R :=
  (jointMatrix (source v)).submatrix (pick i) (fun p => idx (i,p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem split_injective (v : YZ a q h → ℂ)
    (hv : ∀ i, Function.Injective (slice v i).mulVec) :
    Function.Injective (jointMatrix (source v)).mulVec := by
  have eq (f : Fin (nc a h) ⊕ Fin q × Fin (nb a h) → ℂ) (i : Fin a) (r : Test a q h) :
      (jointMatrix (source v)).mulVec f (pick i r) =
      (slice v i).mulVec (fun p => f (idx (i,p))) r := by
    simp only [Matrix.mulVec,dotProduct]
    rw [← Equiv.sum_comp idx,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      exact Finset.sum_eq_zero fun p _ => by rw [off _ _ _ _ _ (Ne.symm hj),zero_mul]
    · simp
  intro f g e
  funext x
  obtain ⟨⟨i,p⟩,rfl⟩ := idx.surjective x
  exact congrFun (hv i (show (slice v i).mulVec (fun p => f (idx (i,p))) =
    (slice v i).mulVec (fun p => g (idx (i,p))) from by
      funext r; rw [← eq,← eq,e])) p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem common_slices (hh : ∀ i : Fin a, ∃ v : YZ a q h → ℂ,
    Function.Injective (slice v i).mulVec) :
    ∃ D : Data ℂ a q h 0, Function.Injective (jointMatrix D).mulVec := by
  let Xs := (MvPolynomial.X : YZ a q h → MvPolynomial (YZ a q h) ℂ)
  have ev (i : Fin a) (v : YZ a q h → ℂ) :
      (slice Xs i).map (MvPolynomial.eval v)=slice v i := by
    have H : mapData (MvPolynomial.eval v) (source Xs)=source v := by
      unfold mapData source
      congr 1
      all_goals funext t j; rcases t with t|t
      all_goals first | exact Fin.elim0 t | simp [Xs,apply_ite]
    ext r p
    exact congrArg (fun M => M (pick i r) (idx (i,p)))
      ((mapJoint (MvPolynomial.eval v) (source Xs)).trans (congrArg jointMatrix H))
  obtain ⟨v,hv⟩ := FieldPolynomialTransfer.common_injective
    (fun _ : Fin a => Test a q h) (fun _ => Cell q h) (slice Xs) (by
      intro i
      obtain ⟨v,hv⟩ := hh i
      exact ⟨v,by rw [ev];exact hv⟩)
  exact ⟨source v,split_injective v (fun i => by rw [← ev]; exact hv i)⟩
end
end ResearchVerification.Friedland.SquareH2.PureSlices

end

section
namespace ResearchVerification.Friedland.SquareH2.PureSlices
open Matrix LiteralParameterGlue
noncomputable section
variable {a q h p : ℕ}

abbrev Slot (h p : ℕ) := Unit ⊕ Fin h ⊕ Fin h ⊕ Fin p
abbrev Choices (a q h : ℕ) := Fin q → Fin a → LA h × LA h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def marks (c : Choices a q h) : YZ a q h → ℂ :=
  fun x => if (if x.2.2.1 then (c x.1 x.2.1).2 else (c x.1 x.2.1).1) = x.2.2.2 then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def point (b : Fin q) (w : LA h × LA h) : Axis q h × Axis q h :=
  (axisAt b w.1,axisAt b w.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def probe (c : Choices a q h) (i : Fin a) : Test a q h → Axis q h × Axis q h
  | (b,.inl t) => point b (c b t)
  | (b,.inr (.inl u)) => point b (u,(c b i).2)
  | (b,.inr (.inr w)) => point b ((c b i).1,w)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem read_Y (c : Choices a q h) (b : Fin q) (t : Fin a) (u : Axis q h) :
    Y (source (marks c)) (.inl (b,t)) u = if axisAt b (c b t).1=u then 1 else 0 := by
  rcases u with ⟨d,j⟩|j <;> cases h : (c b t).1 <;>
    simp [Y,marks,source,h,axisAt,ite_and]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem read_Z (c : Choices a q h) (b : Fin q) (t : Fin a) (u : Axis q h) :
    Z (source (marks c)) (.inl (b,t)) u = if axisAt b (c b t).2=u then 1 else 0 := by
  rcases u with ⟨d,j⟩|j <;> cases h : (c b t).2 <;>
    simp [Z,marks,source,h,axisAt,ite_and]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem read_slice (c : Choices a q h) (i : Fin a) (r : Test a q h) (x : Cell q h) :
    slice (marks c) i r x = if probe c i r=pair x then 1 else 0 := by
  unfold slice
  rw [Matrix.submatrix_apply,read_entry]
  have hx : ∀ b : Fin q, X (source (marks c)) (.inl (b,i)) i = 1 := by
    intro b
    simp [X,source]
  rcases r with ⟨b,t|t|t⟩ <;>
    simp [testEq,localEq,entry,read_Y,read_Z,hx,probe,point,Prod.ext_iff,ite_and]
  all_goals split_ifs <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem from_probe (c : Choices a q h) (i : Fin a)
    (hc : ∀ x : Cell q h,∃ r,probe c i r=pair x) :
    Function.Injective (slice (marks c) i).mulVec := by
  intro v w he
  funext x
  obtain ⟨r,hr⟩ := hc x
  have e := congrFun he r
  simpa [Matrix.mulVec,dotProduct,read_slice,hr,pair_inj.eq_iff,ite_mul] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
def put (d : Fin q × Fin p → Fin h × Fin h) (b : Fin q) : Slot h p → LA h × LA h
  | .inl _ => (.inl 1,.inl 1)
  | .inr (.inl u) => (.inl 1,.inr u)
  | .inr (.inr (.inl u)) => (.inr u,.inl 1)
  | .inr (.inr (.inr t)) => (.inr (d (b,t)).1,.inr (d (b,t)).2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem arrange (i : Fin a) (ha : 2*h+2+p≤a) (hq : h*h≤q*p) (hh : 0<h) :
    ∃ c : Choices a q h, ∀ x : Cell q h, ∃ r,probe c i r=pair x := by
  classical
  have lt : Fintype.card (Slot h p) ≤ Fintype.card {t : Fin a // t≠i} := by
    rw [Fintype.card_subtype_compl (fun t => t=i)]
    simp [Slot]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le lt
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h × Fin h) ≤ Fintype.card (Fin q × Fin p) by simpa using hq)
  let f : Slot h p → Fin a := fun u => (e u).1
  have hf : Function.Injective f := fun _ _ hu => e.injective (Subtype.ext hu)
  let z : Fin h := ⟨0,hh⟩
  let d := Function.extend g id (fun _ => (z,z))
  let c : Choices a q h := fun b => Function.extend f (put d b) (fun _ => (.inl 0,.inl 0))
  have own (b : Fin q) : c b i=(.inl 0,.inl 0) := by
    exact Function.extend_apply' _ _ _ (fun ⟨u,hu⟩ => (e u).2 hu)
  have other (b : Fin q) (w : Slot h p) : c b (f w)=put d b w :=
    hf.extend_apply _ _ _
  refine ⟨c,?_⟩
  rintro (⟨u,w⟩|⟨b,⟨j,k⟩|⟨j,k⟩⟩)
  · have eg : d (g (u,w))=(u,w) := g.injective.extend_apply _ _ _
    refine ⟨((g (u,w)).1,.inl (f (.inr (.inr (.inr (g (u,w)).2))))),?_⟩
    simp [probe,other,put,eg,point,pair,axisAt]
  · fin_cases j
    · exact ⟨(b,.inr (.inr k)),by simp [probe,own,point,pair,axisAt]⟩
    · rcases k with k|k
      · fin_cases k
        · exact ⟨(b,.inr (.inl (.inl 1))),by simp [probe,own,point,pair,axisAt]⟩
        · exact ⟨(b,.inl (f (.inl ()))),by simp [probe,other,put,point,pair,axisAt]⟩
      · exact ⟨(b,.inl (f (.inr (.inl k)))),by simp [probe,other,put,point,pair,axisAt]⟩
  · fin_cases k
    · exact ⟨(b,.inr (.inl (.inr j))),by simp [probe,own,point,pair,axisAt]⟩
    · exact ⟨(b,.inl (f (.inr (.inr (.inl j))))),by simp [probe,other,put,point,pair,axisAt]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pure_heads (a m q h p : ℕ) (ha : 2*h+2+p≤a) (hq : h*h≤q*p)
    (hh : 0<h) (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a) :
    SquareWidthAnchors.BoundedSquare a m := by
  obtain ⟨D,hD⟩ := common_slices (a:=a) (q:=q) (h:=h) (fun i => by
    obtain ⟨c,hc⟩ := arrange i ha hq hh
    exact ⟨marks c,from_probe c i hc⟩)
  exact bounded_of_local a m q h 0 (by omega) hm hr D hD

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pure11 : SquareWidthAnchors.BoundedSquare 11 36 :=
  pure_heads 11 36 16 4 1 (by decide) (by decide) (by decide) rfl (by decide)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem pure13 : SquareWidthAnchors.BoundedSquare 13 55 :=
  pure_heads 13 55 25 5 1 (by decide) (by decide) (by decide) rfl (by decide)
end
end ResearchVerification.Friedland.SquareH2.PureSlices

end

open ResearchVerification.Friedland.SquareH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact GridAnchor7.square
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact PureSlices.pure11
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact GridAnchor9.square
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact PureSlices.pure13
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact GridAnchor11.square
