import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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

namespace Friedland.Word
open scoped BigOperators
abbrev K := ZMod 8191
abbrev B : ℕ := 2^39
def digit (x i : ℕ) := (x >>> (39*i)) % B

theorem base_pos : 0<B := by decide
theorem digit_zero (x : ℕ) : digit x 0=x%B := by simp [digit]
theorem digit_succ (x i : ℕ) : digit x (i+1)=digit (x/B) i := by
  unfold digit
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [Nat.mul_succ, Nat.add_comm _ 39,pow_add]
theorem digit_lt (x i : ℕ) : digit x i<B := Nat.mod_lt _ base_pos

def pack : (n : ℕ) → (Fin n → ℕ) → ℕ
 | 0,_ => 0
 | n+1,f => f 0+B*pack n (fun i => f i.succ)

theorem digit_pack (n : ℕ) (f : Fin n → ℕ) (h : ∀ j, f j<B) (i : Fin n) :
    digit (pack n f) i.val=f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pack,digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [Fin.val_succ,digit_succ,pack,Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt (h 0),zero_add]
      exact ih _ (fun j => h j.succ) i

theorem digit_ax (x y a n : ℕ)
    (h : ∀ i, i<n → digit x i + a*digit y i < B) (i : ℕ) (hi : i<n) :
    digit (x+a*y) i=digit x i+a*digit y i := by
  induction i generalizing x y n with
  | zero =>
    have hh:=h 0 hi
    simp only [digit_zero] at *
    have eq : x+a*y=x%B+a*(y%B)+B*(x/B+a*(y/B)) := by
      calc
        _ = x%B+B*(x/B)+a*(y%B+B*(y/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [digit_zero] at h0
    have eq : x+a*y=x%B+a*(y%B)+B*(x/B+a*(y/B)) := by
      calc
        _ = x%B+B*(x/B)+a*(y%B+B*(y/B)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    have dv : (x+a*y)/B = x/B+a*(y/B) := by
      rw [eq,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt h0,zero_add]
    rw [digit_succ,dv,digit_succ,digit_succ]
    apply ih _ _ (n-1) _ (by omega)
    intro j hj
    rw [← digit_succ,← digit_succ]
    exact h _ (by omega)

theorem digit_add (x y n : ℕ)
    (h : ∀ i,i<n → digit x i+digit y i<B) (i : ℕ) (hi : i<n) :
    digit (x+y) i=digit x i+digit y i := by
  simpa using digit_ax x y 1 n (by simpa using h) i hi

theorem digit_zero_word (i : ℕ) : digit 0 i=0 := by simp [digit]

theorem digit_mul (a y n : ℕ)
    (h : ∀ i,i<n → a*digit y i<B) (i : ℕ) (hi : i<n) :
    digit (a*y) i=a*digit y i := by
  simpa only [digit_zero_word,zero_add] using
    digit_ax 0 y a n (by simpa only [digit_zero_word,zero_add] using h) i hi

theorem sh_and (x y k : ℕ) : (x &&& y) >>> k = (x >>> k) &&& (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  simp only [Nat.testBit_shiftRight,Nat.testBit_and,implies_true]
theorem sh_or (x y k : ℕ) : (x ||| y) >>> k = (x >>> k) ||| (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  simp only [Nat.testBit_shiftRight,Nat.testBit_or,implies_true]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i=digit x i &&& digit y i := by
  simp only [digit,sh_and,B,Nat.and_mod_two_pow]

theorem digit_or (x y i : ℕ) : digit (x ||| y) i=digit x i ||| digit y i := by
  simp only [digit,sh_or,B,Nat.or_mod_two_pow]

theorem digit_shift (x i r : ℕ) (hr : r≤26) :
    digit (x >>> r) i % 8192=digit x i / 2^r % 8192 := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ B),mul_comm (2^r),
    ← Nat.div_div_eq_div_mul]
  have hb : B = 2^r * 2^(39-r) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [hb,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (show 8192 ∣ 2^(39-r) from pow_dvd_pow 2 (show 13≤39-r by omega))]
end Friedland.Word

end

section

namespace Friedland.Word.Multiplication
open Matrix

abbrev F := ZMod 1009
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) F
variable {n : ℕ}
def bits (v : Fin n → F) := pack n fun j => (v j).val
def mix (A X Y : M n) (i : Fin n) (s : Finset (Fin n)) :=
  bits (fun j => -Y i j) + ∑ j ∈ s, (A i j).val * bits (X j)
def limit (n : ℕ) := pack n fun _ => 2^29-1
def test (A X Y : M n) : Bool :=
  decide (∀ i, let z := mix A X Y i Finset.univ
               z = 1009*((z / 1009) &&& limit n))

theorem bound (z : F) : z.val ≤ 1008 := Nat.le_of_lt_succ (ZMod.val_lt z)

theorem digits (v : Fin n → F) (j : Fin n) :
    digit (bits v) j.val=(v j).val := by
  exact digit_pack _ _ (fun k => lt_of_le_of_lt (bound (v k)) (by decide : 1008 < B)) j

theorem scale_lt (a x : ℕ) (h : a≤1008) (g : x≤1008) :
    a*x≤1008*1008 := Nat.mul_le_mul h g

theorem raw (A X Y : M n) (hn : n≤2048) (i : Fin n) (s : Finset (Fin n)) (j : Fin n) :
    digit (mix A X Y i s) j.val ≤ 1008+s.card*(1008*1008) ∧
    (digit (mix A X Y i s) j.val : F) =
      -Y i j + ∑ k ∈ s, A i k*X k j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [mix,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : mix A X Y i (insert k s)=mix A X Y i s+(A i k).val*bits (X k) := by
      simp only [mix,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (mix A X Y i s) l.val+(A i k).val*digit (bits (X k)) l.val
        ≤ 1008+(insert k s).card*(1008*1008) := by
      rw [digits,Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (scale_lt _ _ (bound (A i k)) (bound (X k l)))
      omega
    have hh : ∀ l,l<n →
        digit (mix A X Y i s) l+(A i k).val*digit (bits (X k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ n := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,digits,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,Finset.sum_insert hk]
    ring

theorem multiple (n z : ℕ) (h : z=1009*((z/1009) &&& limit n)) (j : Fin n) :
    (digit z j.val : F)=0 := by
  let q := (z/1009) &&& limit n
  have hb (i : ℕ) (hi : i<n) : 1009*digit q i < B := by
    have hl : digit (limit n) i=2^29-1 :=
      digit_pack n (fun _ => 2^29-1) (fun _ => by decide) ⟨i,hi⟩
    unfold q
    rw [digit_and,hl]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 1009 (Nat.and_le_right)) (by decide : 1009*(2^29-1)<B)
  change z=1009*q at h
  rw [h,digit_mul _ _ n hb _ j.isLt,Nat.cast_mul]
  rw [show ((1009:ℕ) : F)=0 from ZMod.natCast_self _,zero_mul]

theorem sound (A X Y : M n) (hn : n≤2048) (hc : test A X Y=true) : A*X=Y := by
  have h := of_decide_eq_true hc
  ext i j
  have e := multiple n (mix A X Y i Finset.univ) (h i) j
  rw [(raw A X Y hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm
end Friedland.Word.Multiplication

end

section

namespace Friedland.Word.Multiplication.Direct
open Matrix
variable {n : ℕ}

/-- Keep ten bits from each 39-bit digit. Values above 1008 are allowed
in the witness. The conclusion is equality in ZMod 1009. -/
def clip (n x : ℕ) := x &&& pack n (fun _ => 1023)
def unpack (x : Fin n → ℕ) : M n := fun k j => (digit (clip n (x k)) j.val : F)
def total (A : M n) (x : Fin n → ℕ) (i : Fin n) (s : Finset (Fin n)) :=
  bits (fun j => -(1 : M n) i j) + ∑ k ∈ s, (A i k).val * clip n (x k)
def ok (A : M n) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  let z := total A x i Finset.univ
  decide (z=1009*((z/1009) &&& limit n))

theorem clipped (x : ℕ) (j : Fin n) : digit (clip n x) j.val ≤ 1023 := by
  unfold clip
  rw [digit_and,digit_pack n (fun _ => 1023) (fun _ => by decide) j]
  exact Nat.and_le_right

theorem raw_row (A : M n) (x : Fin n → ℕ) (hn : n≤2048)
    (i : Fin n) (s : Finset (Fin n)) (j : Fin n) :
    digit (total A x i s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (total A x i s) j.val : F) =
      -(1 : M n) i j + ∑ k ∈ s, A i k*unpack x k j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [total,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : total A x i (insert k s)=total A x i s+(A i k).val*clip n (x k) := by
      simp only [total,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (total A x i s) l.val+(A i k).val*digit (clip n (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (Nat.mul_le_mul (bound (A i k)) (clipped (x k) l))
      omega
    have hh : ∀ l,l<n →
        digit (total A x i s) l+(A i k).val*digit (clip n (x k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ n := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    unfold unpack
    ring

theorem verified (A : M n) (x : Fin n → ℕ) (hn : n≤2048)
    (h : ∀ i,ok A x i=true) : A*unpack x=1 := by
  ext i j
  have e := multiple n (total A x i Finset.univ) (of_decide_eq_true (h i)) j
  rw [(raw_row A x hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm
end Friedland.Word.Multiplication.Direct

end

section
namespace ResearchVerification.Friedland.SquareH2.MiniCell
open Matrix _root_.Friedland.Word.Multiplication
variable {G A B : Type} [Fintype G] [Fintype A] [Fintype B]
  [DecidableEq G] [DecidableEq A] [DecidableEq B]

abbrev CellCol (G A B : Type) := A ⊕ ((G × B) ⊕ (G × B))
def cellMatrix {K : Type} [CommSemiring K] (o : G)
    (xr xc : G → A → K) (y z : G → B → K) :
    Matrix (A × B × B) (CellCol G A B) K :=
  fun q c => match c with
    | .inl i => if i=q.1 then y o q.2.1*z o q.2.2 else 0
    | .inr (.inl (t,j)) => if j=q.2.1 then xc t q.1*z t q.2.2 else 0
    | .inr (.inr (t,k)) => if k=q.2.2 then xr t q.1*y t q.2.1 else 0

def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℕ) (i : Fin n) :=
  Direct.ok (A.map (Int.castRingHom (ZMod 1009))) x i

end ResearchVerification.Friedland.SquareH2.MiniCell

end

section

namespace Friedland.Word.Multiplication.Direct
open Matrix
variable {n : ℕ}

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate f i + f i

theorem accumulation (f : ℕ → ℕ) (k : ℕ) :
    accumulate f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [accumulate]
  | succ k ih => rw [accumulate,ih,Finset.sum_range_succ]

def repeatWord (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => c+B*repeatWord c i

theorem repeated (c k : ℕ) : repeatWord c k = pack k (fun _ => c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatWord,pack,ih]

theorem pack_zero (k : ℕ) : pack k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,ih,mul_zero,zero_add]

theorem pack_unit (c : ℕ) (i : Fin n) :
    pack n (fun j => if i=j then c else 0) = c*B^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have e (j : Fin k) : (0 : Fin (k+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [pack,e,pack_zero]
    | succ i =>
      simp only [pack,Fin.succ_ne_zero,if_false,Fin.succ_inj,Fin.val_succ,ih]
      ring

theorem neg_unit (i : Fin n) :
    bits (fun j => -(1 : M n) i j) = 1008*B^i.val := by
  rw [← pack_unit]
  unfold bits
  congr 1
  funext j
  by_cases h : i=j
  · subst j
    simp only [Matrix.one_apply_eq,if_true]
    decide
  · simp [h]

def sparseTerm (A : M n) (x : Fin n → ℕ) (i : Fin n) (k : ℕ) : ℕ :=
  if h : k<n then
    let a := (A i ⟨k,h⟩).val
    if a=0 then 0 else a * (x ⟨k,h⟩ &&& repeatWord 1023 n)
  else 0

def quick (A : M n) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  let z := 1008*B^i.val + accumulate (sparseTerm A x i) n
  decide (z=1009*((z/1009) &&& repeatWord (2^29-1) n))

theorem quick_eq (A : M n) (x : Fin n → ℕ) (i : Fin n) : quick A x i = ok A x i := by
  have h : accumulate (sparseTerm A x i) n = ∑ k, (A i k).val * clip n (x k) := by
    rw [accumulation,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp only [sparseTerm,dif_pos k.isLt,clip,repeated]
    split
    · simp_all
    · rfl
  simp only [quick,ok,total,neg_unit,h,repeated,limit]
end Friedland.Word.Multiplication.Direct

end

section
namespace Friedland.Word.Multiplication.Sparse
open Matrix Direct
variable {K : Type} [Fintype K] {n : ℕ}

def total (A : K → F) (x : K → ℕ) (i : Fin n) (s : Finset K) :=
  bits (fun j => -(1 : M n) i j) + ∑ k ∈ s, (A k).val * clip n (x k)
theorem raw_row (A : K → F) (x : K → ℕ) (hn : Fintype.card K≤2048)
    (i : Fin n) (s : Finset K) (j : Fin n) :
    digit (total A x i s) j.val ≤ 1008+s.card*(1008*1023) ∧
    (digit (total A x i s) j.val : F) =
      -(1 : M n) i j + ∑ k ∈ s, A k*(digit (clip n (x k)) j.val : F) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [total,Finset.sum_empty,add_zero,digits,Finset.card_empty,zero_mul,
      ZMod.natCast_zmod_val]
    exact ⟨bound _,trivial⟩
  | insert k s hk ih =>
    have e : total A x i (insert k s)=total A x i s+(A k).val*clip n (x k) := by
      simp only [total,Finset.sum_insert hk]
      omega
    have h (l : Fin n) : digit (total A x i s) l.val+(A k).val*digit (clip n (x k)) l.val
        ≤ 1008+(insert k s).card*(1008*1023) := by
      rw [Finset.card_insert_of_notMem hk]
      have h' := Nat.add_le_add (ih l).1 (Nat.mul_le_mul (bound (A k)) (clipped (x k) l))
      omega
    have hh : ∀ l,l<n →
        digit (total A x i s) l+(A k).val*digit (clip n (x k)) l < B := by
      intro l hl
      have u : (insert k s).card ≤ Fintype.card K := by simpa using Finset.card_le_univ (insert k s)
      refine lt_of_le_of_lt (h ⟨l,hl⟩) ?_
      unfold B
      omega
    rw [e,digit_ax _ _ _ n hh j.val j.isLt]
    refine ⟨h j,?_⟩
    rw [Nat.cast_add,(ih j).2,Nat.cast_mul,ZMod.natCast_zmod_val,Finset.sum_insert hk]
    ring


theorem right_product (A : Matrix (Fin n) K F) (x : K → ℕ) (hn : Fintype.card K ≤ 2048)
    (h : ∀ i, let z := total (A i) x i Finset.univ
              z=1009*((z/1009) &&& limit n)) :
    A * Matrix.of (fun k (j : Fin n) => (digit (clip n (x k)) j.val : F))=1 := by
  ext i j
  have e := multiple n (total (A i) x i Finset.univ) (h i) j
  rw [(raw_row (A i) x hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm

abbrev PairData := ℕ → ℕ → ℕ
structure Data where
  xr : PairData
  xc : PairData
  y : PairData
  z : PairData
  base : ℕ → ℕ
  left : PairData
  right : PairData

variable {a d g : ℕ}
abbrev Col (a d g : ℕ) := ResearchVerification.Friedland.SquareH2.MiniCell.CellCol (Fin g) (Fin a) (Fin d)
abbrev Row (a d : ℕ) := Fin a × Fin d × Fin d

def answer (D : Data) : Col a d g → ℕ
  | .inl i => D.base i
  | .inr (.inl (t,j)) => D.left t j
  | .inr (.inr (t,k)) => D.right t k

def coeff (o : Fin g) (D : Data) : Matrix (Row a d) (Col a d g) ℕ :=
  ResearchVerification.Friedland.SquareH2.MiniCell.cellMatrix o
    (fun t i => D.xr t i) (fun t i => D.xc t i) (fun t i => D.y t i) (fun t i => D.z t i)

def piece (n u v w : ℕ) :=
  let c := u*v%1009
  if c=0 then 0 else c*(w &&& repeatWord 1023 n)

theorem piece_eq (n u v w : ℕ) :
    piece n u v w = ((↑(u*v) : F).val)*clip n w := by
  unfold piece
  simp only [clip,repeated,ZMod.val_natCast]
  split
  · simp_all
  · rfl

def term (D : Data) (n o g i j k : ℕ) :=
  piece n (D.y o j) (D.z o k) (D.base i) +
  (accumulate (fun t => piece n (D.xc t i) (D.z t k) (D.left t j)) g +
   accumulate (fun t => piece n (D.xr t i) (D.y t j) (D.right t k)) g)

theorem sum_eq (o : Fin g) (D : Data) (n : ℕ) (q : Row a d) :
    (∑ c : Col a d g, (↑(coeff o D q c) : F).val * clip n (answer D c)) =
      term D n o g q.1 q.2.1 q.2.2 := by
  unfold term
  rw [accumulation,accumulation,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [coeff,ResearchVerification.Friedland.SquareH2.MiniCell.cellMatrix,
    answer,apply_ite,ite_mul,piece_eq]

def valid (D : Data) (n o g i j k r : ℕ) : Bool :=
  let z := 1008*B^r + term D n o g i j k
  decide (z=1009*((z/1009) &&& repeatWord (2^29-1) n))

theorem product (o : Fin g) (D : Data) (e : Fin n ≃ Row a d)
    (hn : Fintype.card (Col a d g)≤2048)
    (h : ∀ q : Row a d,valid D n o g q.1 q.2.1 q.2.2 (e.symm q)=true) :
    ((coeff o D).submatrix e id).map (Nat.castRingHom F) *
     Matrix.of (fun (k : Col a d g) (j : Fin n) => (digit (clip n (answer D k)) j.val : F))=1 := by
  apply right_product _ (answer D) hn
  intro i
  have u := h (e i)
  rw [Equiv.symm_apply_apply] at u
  unfold valid at u
  have hcast (m : ℕ) : (Nat.castRingHom F) m = (m : F) := rfl
  simp only [total,Matrix.map_apply,Matrix.submatrix_apply,hcast,id_eq,neg_unit,
    sum_eq,limit]
  simpa only [repeated,decide_eq_true_eq] using u
end Friedland.Word.Multiplication.Sparse

end

section
namespace Friedland.Word.Multiplication.Sparse
open Matrix Direct
open ResearchVerification.Friedland.SquareH2
open ResearchVerification.Friedland.SquareH2.DistinguishedGrid
variable {K : Type} [Fintype K] {n a d g : ℕ}

set_option maxHeartbeats 3000000 in
theorem lift_right (A : Matrix (Fin n) K ℕ) (X : Matrix K (Fin n) ℕ)
    (h : A.map (Nat.castRingHom F) * X.map (Nat.castRingHom F) = 1) :
    Function.Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
  let : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
  let T := (A*X).map (Nat.castRingHom ℤ)
  have hm : T.map (Int.castRingHom F) = 1 := by
    have aux : T.map (Int.castRingHom F) = (A*X).map (Nat.castRingHom F) := by
      ext i j
      change (((A*X) i j : ℤ) : F) = ((A*X) i j : F)
      simp
    rw [aux,Matrix.map_mul,h]
  have hd : T.det ≠ 0 := by
    intro ht
    have h' := congrArg Matrix.det hm
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,ht,map_zero,Matrix.det_one] at h'
    exact zero_ne_one h'
  have hu : IsUnit (T.map (Int.castRingHom ℂ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    change (T.det : ℂ) ≠ 0
    exact_mod_cast hd
  have hc : T.map (Int.castRingHom ℂ) = (A*X).map (Nat.castRingHom ℂ) := by
    ext i j
    change (((A*X) i j : ℤ) : ℂ) = ((A*X) i j : ℂ)
    simp
  rw [hc,Matrix.map_mul] at hu
  intro y
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  exact ⟨(X.map (Nat.castRingHom ℂ)).mulVec v,(Matrix.mulVec_mulVec _ _ _).trans hv⟩

set_option maxHeartbeats 3000000 in
theorem cell_witness (o : Fin g) (D : Data) (e : Fin n ≃ Row a d)
    (hn : Fintype.card (Col a d g)≤2048)
    (hc : ∀ i : Fin a,D.xr o i=D.xc o i)
    (h : ∀ q : Row a d,valid D n o g q.1 q.2.1 q.2.2 (e.symm q)=true) :
    Witness (A:=Fin a) (B:=Fin d) o := by
  let X : Matrix (Col a d g) (Fin n) ℕ := fun k j => digit (clip n (answer D k)) j.val
  have hs := lift_right ((coeff o D).submatrix e id) X (product o D e hn h)
  let xr : Fin g → Fin a → ℂ := fun t i => D.xr t i
  let xc : Fin g → Fin a → ℂ := fun t i => D.xc t i
  let y : Fin g → Fin d → ℂ := fun t i => D.y t i
  let z : Fin g → Fin d → ℂ := fun t i => D.z t i
  refine ⟨xr,xc,y,z,?_,?_⟩
  · funext i
    simp only [xr,xc,hc]
  have he (q : Row a d) (c : Col a d g) :
      cellMatrix o xr xc y z q c = (Nat.castRingHom ℂ) (coeff o D q c) := by
    change cellMatrix o xr xc y z q c = (coeff o D q c : ℂ)
    rcases c with i|⟨t,j⟩|⟨t,k⟩
    · by_cases h : i=q.1 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,y,z,h]
    · by_cases h : j=q.2.1 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,xc,z,h]
    · by_cases h : k=q.2.2 <;> simp [cellMatrix,coeff,MiniCell.cellMatrix,xr,y,h]
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨v,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  have hq := congrFun hv i
  simpa only [Matrix.mulVec,dotProduct,he,Matrix.map_apply,Matrix.submatrix_apply,id_eq] using hq
end Friedland.Word.Multiplication.Sparse

end

section
namespace ResearchVerification.Friedland.SquareH2.SparseCell9
open _root_.Friedland.Word.Multiplication.Sparse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xr (t i : ℕ) : ℕ := (0x1ad239b78b2c74dca0f71b200000d5fea918d3d24fba56d3dc800003180b2a737c89a6f142b88d00000fa7c49c5a80f716cdb58ba8000009982bd7b23aaf9bb302a1200000e9fe9ab86e24f41d72771b000000f34425eb67d771d5d8d507000002c62da5c816654f53fdecf4000031b3436d4baec0c4bf3f9b3000006cb1fe718f6e888c2477a78000003b317acc33516542f1de7400000317af471c1ad1d54415f7a4000001c76292def45f562a285c50000066f6f607a73c7b6d6e695fc000012b4a750a9bd57d1f40e52100000d18f6219cddb15836db478000000f824a9e81903a09d366d4600000d986e2649a6e6b90d8603c800000ef890baf9ab9e7061b0cfa000002be9a433e3f7e92f44bc5900000185b2e4db3873b6018153260000006a31252f2f0cbbf1b44a4800002045c03dbc2c57fcce6518d000000975bb8647907708543e7c800001c31de444e5262a317922880000089a59b2bf06bfefc98bfc78000001d19549d2488033ce92f8a0000070e443e288914289c0133940000202a5cb1e2becb1d37b922700000726cfb1c773fa56c8aac6740000196edcaa3f67aa17eff045100000cc07fcd4ca9027b3242b26c00002a368c89e53442d736d08520000048c232dd6191d69ae7057d4000014c77e0d23baba1b16aefd500000f8e36ee35b70646ee219eb0000026bf94f21015bb16dc939f60000092e2863d867b848645eba1c0000032f86c206c16406fe0176a000005b67b3260d30df208b9ea84000000000000000000000000000004010000000000000000000000001004000000000000000000000000401000000000000000000000000100400000000000000000000000040100000000000000000000000010040000000000000000000000004010000000000000000000000001004000000000000000000000000001 >>> (10*(t*11+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xc (t i : ℕ) : ℕ := (0x38304123d8e91c309452a98000004af51191518718b48d0e67c00001e853ce84260b228c3f526d000005f8c417bc36e2da42646224000015f565b6712dbc7f433586300000680f0cbac1f7ed936bef944000021b47dd46a4031a2b87e571000007f6a01d0943473429801ddc0000358a73bf63679fbbc0a2242000000554b33c399f6fe303636e400003c9ed0583a7df9f9f1ac54100000ce65ef85c574f3a6cfb2a7800003a572958e20540a06e389a50000015aab18e0d31616d3fbd24800001e84077e1ec58c5d910fa6700000e90f76afadf10029a212c98000010cb722ab3f9d7ada1d097600000b3238c66c96b4834d6446a400003ae2b9ddbd1ecdaadc4bb660000014bc41323206308ddc4999800000766cae266fd59f3ecacc7500000a1da45dad1115613e61267000001ae622dae7cd4d50da56aba00000df86ce33b685cd1fbfd9230000013550fead8ee31ac5edf85000000d54a783c84d1ad0f8def328000015ef05ff0d5996d09060031000007c1b1bf5b43896e145a7cb000002c1f869a8b2244837e3eec000000bcc3390ef0c119a943caf4000002dfe898c04f93fb138a304100000046c92fcba8854c444de0f000003531ce829eceb93934521d100000e6e7502d3b18d6394b42b5800002d3558f848d040e0832b09c000001c39632fa156f2621cb90b000000bffa56eb2fa3c75619e727000006cfd72fb3922ab88d83fa9800000bf54d194fd785d3d222bab000007e4d0cb923693de0eeefb9c000000000000000000000000000004000000000000000000000000001000000000000000000000000000400000000000000000000000000100000000000000000000000000040000000000000000000000000010000000000000000000000000004000000000000000000000000001000000000000000000000000000001 >>> (10*(t*11+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def y (t i : ℕ) : ℕ := (0x10000000000000000000000400000000000000000000010000000000000000000000400000000000000000000009cf2f000000000000000003ec16800000000000000000202ab0000000000000000027e89c0000000000000000067862000000000000000000a0bd8000000000000000005c4eb0000000000000000022dab400000000000000000f18a300000000000000000000001a3ac4000000000000000007749a0000000000000000032a2c4000000000000000004c4bd000000000000000001af69c0000000000000000071b68000000000000000003cb450000000000000000009e903000000000000000003a4f700000000000000000000000e44bc0000000000000000018e0600000000000000000006eac0000000000000000032c69000000000000000000517a600000000000000000042690000000000000000001107d0000000000000000012a3540000000000000000069c060000000000000000000000344478000000000000000006b4880000000000000000018c5540000000000000000069d7c0000000000000000038b74400000000000000000125b1000000000000000001947ac0000000000000000043dc9000000000000000003403d00000400000000000000000000000040000000000000000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000400000000000000000000000040100001000010000100001 >>> (10*(t*9+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (t i : ℕ) : ℕ := (0x1000000000000000000000040000000000000000000001000000000000000000000040000000000000000000000700c3000000000000000001ab6580000000000000000000fbd000000000000000002015e8000000000000000008d9ec0000000000000000029f9ac0000000000000000018b4a000000000000000001a2314000000000000000008d6fb00000000000000000000000d3a9c0000000000000000070d39000000000000000001d9bb800000000000000000d408500000000000000000097cfc00000000000000000d06b5000000000000000002a0244000000000000000005149b0000000000000000024527c000000000000000000000002ea8000000000000000000cae4000000000000000000cbb9e0000000000000000026e31c0000000000000000082c90000000000000000000a28bc0000000000000000062fb3000000000000000003a024c000000000000000000154500000000000000000000000ad814000000000000000004f35b0000000000000000034dde400000000000000000da00c000000000000000000349340000000000000000075629000000000000000002e1d94000000000000000003f9b5000000000000000001f0a500000400000000000000000000000040000000000000000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000400000000000000000000000040100001000010000100001 >>> (10*(t*9+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lane (x j : ℕ) := (x >>> (48*j)) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask (k : ℕ) := 1023 * (((1 <<< (48*k))-1)/((1 <<< 48)-1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def reduce (m x : ℕ) := x - 1009 * (((2128329*x) >>> 31) &&& m)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inv (a : ℕ) := a^1007%1009

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def clear (m p j y : ℕ) := if lane y j = 0 then y else reduce m (y + ((1009-lane y j)%1009)*p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def eliminate (m : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_,done => done.reverse
  | f+1,j,todo,done =>
    match todo.find? (fun x => lane x j != 0) with
    | none => []
    | some x =>
      let p := reduce m (inv (lane x j) * x)
      let F := clear m p j
      eliminate m f (j+1) ((todo.erase x).map F) (p::done.map F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def candidate (n : ℕ) (rows : List ℕ) : Array ℕ :=
  ((eliminate (mask (n+n)) n 0
      (rows.zipWith (fun x j => x + (1 <<< (48*(n+j)))) (List.range n)) []).map
      (fun v => v >>> (48*n))).toArray


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def decompress (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (((x >>> (21*i)) % 1024) <<< (48*((x >>> (21*i+10))%2048))) + decompress x i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def repack (n x : ℕ) := (List.range n).foldl (fun acc j => acc + (lane x j <<< (39*j))) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows0 : List ℕ := [decompress 0x12a0088a0042a00213401 4,decompress 0x2700212401 2,decompress 0x12a0088d0042a00213c01 4,decompress 0x2800212801 2,decompress 0x12a008900042a00214401 4,decompress 0x2900212c01 2,decompress 0x12a008940042a00214c01 4,decompress 0x2a80213001 2,decompress 0x950042b00215001 3,decompress 0x2f00215c01 2,decompress 0x16001 1,decompress 0x2f00216401 2,decompress 0x16801 1,decompress 0x2f00216c01 2,decompress 0x17001 1,decompress 0x2f00217401 2,decompress 0x17c01 1,decompress 0x3000217801 2,decompress 0x12a0088a0043400218401 4,decompress 0x3100212401 2,decompress 0x12a0088d0043400218c01 4,decompress 0x3200212801 2,decompress 0x12a008900043400219401 4,decompress 0x3300212c01 2,decompress 0x12a008940043400219c01 4,decompress 0x3480213001 2,decompress 0x95004350021a001 3,decompress 0x390021ac01 2,decompress 0x1b001 1,decompress 0x390021b401 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows30 : List ℕ := [decompress 0x1b801 1,decompress 0x390021bc01 2,decompress 0x1c001 1,decompress 0x390021c401 2,decompress 0x1cc01 1,decompress 0x3a0021c801 2,decompress 0x12a0088a0043e0021d401 4,decompress 0x3b00212401 2,decompress 0x12a0088d0043e0021dc01 4,decompress 0x3c00212801 2,decompress 0x12a008900043e0021e401 4,decompress 0x3d00212c01 2,decompress 0x12a008940043e0021ec01 4,decompress 0x3e80213001 2,decompress 0x950043f0021f001 3,decompress 0x430021fc01 2,decompress 0x20001 1,decompress 0x4300220401 2,decompress 0x20801 1,decompress 0x4300220c01 2,decompress 0x21001 1,decompress 0x4300221401 2,decompress 0x21c01 1,decompress 0x4400221801 2,decompress 0x12a008930044500222401 4,decompress 0x4580212401 2,decompress 0x12a008930044680223001 4,decompress 0x4700212801 2,decompress 0x12a008930044800223c01 4,decompress 0x4880212c01 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows60 : List ℕ := [decompress 0x12a008940044980224801 4,decompress 0x4b00213001 2,decompress 0x970044a80224c01 3,decompress 0x4f80226001 2,decompress 0x26401 1,decompress 0x4f80226801 2,decompress 0x26c01 1,decompress 0x4f80227001 2,decompress 0x27401 1,decompress 0x4f80227801 2,decompress 0x28001 1,decompress 0x5080227c01 2,decompress 0x4a80222801 2,decompress 0x12401 1,decompress 0x4a80223401 2,decompress 0x12801 1,decompress 0x4a80224001 2,decompress 0x12c01 1,decompress 0x4a80225001 2,decompress 0x13001 1,decompress 0x25401 1,decompress 0x4d0040080200001 3,decompress 0x2700202801 2,decompress 0x4f0040980200001 3,decompress 0x2800207001 2,decompress 0x510041280200001 3,decompress 0x290020b801 2,decompress 0x530041b80200001 3,decompress 0x2a80210001 2,decompress 0x2b00200001 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows90 : List ℕ := [decompress 0x2b80200801 2,decompress 0x2c00202c01 2,decompress 0x2c80205001 2,decompress 0x2d00207401 2,decompress 0x2d80209801 2,decompress 0x2e0020bc01 2,decompress 0x2e8020e001 2,decompress 0x2f80210401 2,decompress 0x18001 1,decompress 0x610040180200001 3,decompress 0x3100203001 2,decompress 0x630040a80200001 3,decompress 0x3200207801 2,decompress 0x650041380200001 3,decompress 0x330020c001 2,decompress 0x670041c80200001 3,decompress 0x3480210801 2,decompress 0x3500200001 2,decompress 0x3580201001 2,decompress 0x3600203401 2,decompress 0x3680205801 2,decompress 0x3700207c01 2,decompress 0x378020a001 2,decompress 0x380020c401 2,decompress 0x388020e801 2,decompress 0x3980210c01 2,decompress 0x1d001 1,decompress 0x750040280200001 3,decompress 0x3b00203801 2,decompress 0x770040b80200001 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows120 : List ℕ := [decompress 0x3c00208001 2,decompress 0x790041480200001 3,decompress 0x3d0020c801 2,decompress 0x7b0041d80200001 3,decompress 0x3e80211001 2,decompress 0x3f00200001 2,decompress 0x3f80201801 2,decompress 0x4000203c01 2,decompress 0x4080206001 2,decompress 0x4100208401 2,decompress 0x418020a801 2,decompress 0x420020cc01 2,decompress 0x428020f001 2,decompress 0x4380211401 2,decompress 0x22001 1,decompress 0x890040380200001 3,decompress 0x4580204001 2,decompress 0x8c0040c80200001 3,decompress 0x4700208801 2,decompress 0x8f0041580200001 3,decompress 0x488020d001 2,decompress 0x920041e80200001 3,decompress 0x4b00211801 2,decompress 0x4b80200001 2,decompress 0x4c00202001 2,decompress 0x4c80204401 2,decompress 0x4d00206801 2,decompress 0x4d80208c01 2,decompress 0x4e0020b001 2,decompress 0x4e8020d401 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows150 : List ℕ := [decompress 0x4f0020f801 2,decompress 0x5000211c01 2,decompress 0x28401 1,decompress 0x480200001 2,decompress 0x4801 1,decompress 0xd80200001 2,decompress 0x9001 1,decompress 0x1680200001 2,decompress 0xd801 1,decompress 0x1f80200001 2,decompress 0x12001 1,decompress 0x1 1,decompress 0x2a1ebd4f86aa7540536e5a9932d4bb5ea5753527afa91bc89e5dc4ef702754b939d7c9c5664dfa726d589354949a00c4c801 19,decompress 0x15175ea803553ca029c72d4d196a61af52da9a94d7d495e44f1222773d93afbc9ce744e10e26e739365f89a8d84d0f3 18,decompress 0x19d0d4cda80665cb32e65995ebcca35e64b53321af98ebc8c233460e22304d3981d3cc07d45ff632fd7617d308be7624c801 19,decompress 0xcff5e67835338a019a72ccc196659af327a9991d7cc7de4612673060e182880c0c20601922febb17e974bed1e5f145 18,decompress 0x1f9ebcfc06a7dd403ece59f532cfa35e7cf533e5af9f1bc8ef1f8777113b8369db4b4ed032766193b0771d7f58eb7484c801 19,decompress 0xf3f5e798353caa01e472cf1b5e78b533c2659e0d7cefde477a183bbc19dcd34eda8c76a603b27c1d8ea0ebd68758ef 18,decompress 0x2b3ebd5886aabd4055ae5aab32d54b5ea9f5354bafaa3bc91f90c8fa6847bf023c4a91de9e8ea25473b7a38cd11bad24c801 19,decompress 0x15a75eac835560a02ae72d56196aa9af551a9aa6d7d525e48ffc547de0a3d1891e7aa8ece8474892392cd1c46e8deee 18,decompress 0x9900242baf2121a90850083b96418cb20ad7904d4c81ebe40af22034c10067c7fcda3f889 14,decompress 0x150b58a7f6853b3c29b4214cfb0a5d4252a1ca93bb148f6c516ee289b8143a5ca16be506b32809293fe9c9f5624f406 18,decompress 0x151358a836853d3c29c4214d7b0a614252c1ca94bb14976c515222893d943fbca16745050e2803613f39c9f2fc4f4f3 18,decompress 0xceed066e7833284197f60cab58651423241c990bb0c776c6359a3191118b69cc569e627ea311b1987bb0c3184617b1 18,decompress 0xcfb5867b683393c19a420cc7b0659423261c991bb0c7f6c636673180e18b880c542062592310bb187974c351e61545 18,decompress 0xfcb587e3683ef3c1f6420fafb07d1423e61c9f2bb0f8f6c7c0fc3df889ee1b4f6a5a7b0193d70c9ea3b8f4fac7a3a4 18,decompress 0xf84307bf833dda69ed518f64c07acf83d5d41e9ad0f41de79dac3cdb41e59e0f221078d423c41c9e1f60f05d877fb6 18,decompress 0x159b58ac76855f3c2ad42155fb0aa54254e1caa5bb151f6c9208648f34246f8122a549134f48712a42dbd20e6890169 18,decompress 0x15a358acb685613c2ae421567b0aa9425501caa6bb15276c923c548fe0a4618922faa910e8486892422cd20c6e902ee 18,decompress 0x429ac213b41089e083a1041bd820aa11040e481dd840bb615b4c0ac67c55cda2a889 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows180 : List ℕ := [decompress 0x2c4d5561232b00ac57d4b2bc5155d20eae0ba56fe9ab5798a75dc537702994b94bd7ca5566527a729158947494a300c4c801 19,decompress 0x1637a6b17555868cac12b15fd2caf54557683ab92e95b3cc5392229b3d94cfbca5e745290e292739485f8a38d8518f3 18,decompress 0x2d7f4d6aeaab4d195a2562cfa5966a8ab2d075925d2c7798d433469e2234cd39a5d3cd27d468f63345761a1308d07624c801 19,decompress 0x16c7a6b5b555a88cad22b16852cb394559883aca2e9643cc6a26734e0e1a6880d2c2069192346bb1a2974d0d1e68145 18,decompress 0x2e9f4d73eaab95195c6562e1a596fa8ab75075b65d2d9799049f88231140e36a064b5028328121940677202f5900f484c801 19,decompress 0x1757a6ba3555cc8cae42b17152cb81455bc83adc2e96d3cc82618411c1a07d350328c816604087c203ea101568804ef 18,decompress 0x2fbf4d7ceaabdd195ea562f3a5978a8abbd075da5d2eb7992890c9426849ff024e4a926e9e93225497b7a4acd124ad24c801 19,decompress 0x17e7a6beb555f08caf62b17a52cbc9455e083aee2e9763cc947c54a1e0a4f189277aa934e84988924b2cd2546e926ee 18,decompress 0x9900245fd322daa9154648a15844e96224a291141c8817443de621d4c10d67c864da42c89 14,decompress 0x162370b0957580632becfd5e7b8ae887571ecab73995af8c55eee2adb8155a5caa6be54eb32a492951e9ca856253c06 18,decompress 0x1631ccb15b8586abac13195fe7eaf7dc57643ab9f655b78c55d222ad3d955fbcaa67454d0e2a43615139ca82fc53cf3 18,decompress 0x16b9ccb55b85a6abad131967e7eb37dc59643ac9f6563f8c6c59a361111af69cd769e6b7ea359b19abbb0d51846a7b1 18,decompress 0x16c1ccb59b85a8abad23196867eb3bdc59843acaf656478c6c6673600e1af880d74206b592358bb1ab974d551e6a545 18,decompress 0x1749ccb9db85caabae331970e7eb7fdc5ba43adbf656cf8c848fc42388a101b507a5a8381941b0ca0c3b905fac82ba4 18,decompress 0x1751ccba1b85ccabae43197167eb83dc5bc43adcf656d78c84a18423c1a10d3507a8c83a6041a7c20cea105d68828ef 18,decompress 0x17d9ccbe5b85eeabaf531979e7ebc7dc5de43aedf6575f8c968864b334258f812ba5495b4f4ab12a54dbd29e6894969 18,decompress 0x17e1ccbe9b85f0abaf63197a67ebcbdc5e043aeef657678c96bc54b3e0a581892bfaa958e84aa892542cd29c6e94aee 18,decompress 0x45ce622cdc11555c8a18c44f3f225ee11121c887b243fc61634c0b067c57cda2b889 13,decompress 0x30d869858dcc24cc60e20b0572581870c057f5fdc22fd4d0b05dc57f702bd4b95dd7cae56656fa72b558959494ac00c4c801 19,decompress 0x187434c306e6146630810583392c1038604bfb00e117fa68581222bf3d95efbcaee745710e2b67395a5f8ac8d8560f3 18,decompress 0x31f8698e8dcc6ccc63220b177258a870c4d7f621c230f4d0dd3346e622370d39b7d3cdb7d46d763369761b3308d97624c801 19,decompress 0x190434c786e6386631a1058c392c5838628bfb12e1188a686ea673720e1b8880dbc206d99236abb1b4974d9d1e6c945 18,decompress 0x331869978dccb4cc65620b2972593870c957f647c23214d10d9f886b1143236a184b50b83285a1942a77214f5909f484c801 19,decompress 0x199434cc06e65c6632c10595392ca03864cbfb24e119126886e18435c1a19d350c28c85e6042c7c215ea10a56884cef 18,decompress 0x343869a08dccfccc67a20b3b7259c870cdd7f66bc23334d13190c98a684c3f02604a92fe9e97a254bbb7a5ccd12dad24c801 19,decompress 0x1a2434d086e6806633e1059e392ce838670bfb36e119a26898fc54c5e0a61189307aa97ce84bc8925d2cd2e46e96eee 18,decompress 0x990024921a2463712233090882481c923e1c11e5fc8ef08471342374c11a67c8ccda46089 14,decompress 0x18685cc2e75612a7b0789182aeec0dec6032b2fe7097ee325a6ee2d1b8167a5cb36be596b32c892963e9cb156258406 18,decompress 0x18705cc3275614a7b08891832eec11ec6052b3007097fe325a5222d13d967fbcb36745950e2c83616339cb12fc584f3 18,decompress 0x18f85cc7675636a7b198918baeec55ec6272b31070987e3270d9a385111c169ce069e6ffea37db19bdbb0de1846efb1 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows210 : List ℕ := [decompress 0x19005cc7a75638a7b1a8918c2eec59ec6292b31270988e3270e673840e1c1880e04206fd9237cbb1bd974de51e6ed45 18,decompress 0x19885ccbe7565aa7b2b89194aeec9dec64b2b32370990e32890fc44788a221b510a5a8801943f0ca1e3b90efac873a4 18,decompress 0x19905ccc27565ca7b2c891952eeca1ec64d2b3247099163289218447c1a22d3510a8c8826043e7c21eea10ed68870ef 18,decompress 0x1a185cd067567ea7b3d8919daeece5ec66f2b33570999e329b0864d73426af8134a549a34f4cf12a66dbd32e6899169 18,decompress 0x1a205cd0a75680a7b3e8919e2eece9ec6712b3367099a6329b3c54d7e0a6a18934faa9a0e84ce892662cd32c6e992ee 18,decompress 0x4902e2473a92253c90c484817723ef611e9588eb844731916b4c0b467c59cda2c889 13,decompress 0x355189a9cfed441b69f63b4d3f1a5a9ad250a68fed3452d8b95dc5c7702e14b96fd7cb75665b7a72d95896b494b500c4c801 19,decompress 0x1ab0c4d527f6a40db50b1da71f8d314d69485348f69a316c5c9222e33d970fbcb7e745b90e2da7396c5f8b58d85a8f3 18,decompress 0x367189b2cfed8c1b6c363b5f3f1aea9ad6d0a6b3ed3572d8e633472e22394d39c9d3ce47d471f6338d761c5308e27624c801 19,decompress 0x1b40c4d9a7f6c80db62b1db01f8d794d6b88535af69ac16c732673960e1ca880e4c207219238ebb1c6974e2d1e71145 18,decompress 0x379189bbcfedd41b6e763b713f1b7a9adb50a6d7ed3692d9169f88b31145636a2a4b5148328a21944e77226f5912f484c801 19,decompress 0x1bd0c4de27f6ec0db74b1db91f8dc14d6dc8536cf69b516c8b618459c1a2bd351528c8a6604507c227ea113568894ef 18,decompress 0x27e1893ecfe9f01b4f763a7a3f13ca9a9e10a4efed2762d93a90c9d2684e7f02724a938e9e9c2254dfb7a6ecd136ad24c801 19,decompress 0x1480c4a3e7f51c0da8db1d461f8a2d4d51485289f694416c9d7c54e9e0a73189397aa9c4e84e08926f2cd3746e9b6ee 18,decompress 0x990024c4622613f92f06c9758e4b4fc258a692b428957b44a4b62514c12767c934da49489 14,decompress 0x1aaabad4dd56a2b7b4f2e9a6bd0d2cf66934fb47ee1a2d7a5eeee2f5b8179a5cbc6be5deb32ec92975e9cba5625cc06 18,decompress 0x1ab2bad51d56a4b7b502e9a73d0d30f66954fb48ee1a357a5ed222f53d979fbcbc6745dd0e2ec3617539cba2fc5ccf3 18,decompress 0x1b3abad95d56c6b7b612e9afbd0d74f66b74fb59ee1abd7a7559a3a8d39d3888e969e747ea3a1b19cfbb0e7184737b1 18,decompress 0x1b42bad99d56c8b7b622e9b03d0d78f66b94fb5aee1ac57a756673a9101d3070e9420745923a0bb1cf974e751e73545 18,decompress 0x1bcabadddd56eab7b732e9b8bd0dbcf66db4fb6bee1b4d7a8d8fc46b88a341b519a5a8c8194630ca303b917fac8bba4 18,decompress 0x1bd2bade1d56ecb7b742e9b93d0dc0f66dd4fb6cee1b557a8da1846bc1a34d3519a8c8ca604627c230ea117d688b8ef 18,decompress 0x14390ca1a6850bf02844a941e9ea0a25503b7a80cd13fad29f95d4faeaa7c5bd3d9749e9e84f27b278a7d3bf709dabd 18,decompress 0x1482baa3dd551cb7a8d2e9463d0a2cf65154fa89ee14457aa1fc550de0a85189427aaa0ce8504892812cd4046e9feee 18,decompress 0x4c55d260ea92f5bc971744b5e82587b12ba7c957704a6bd1734c0b867c5bcda2d889 13,decompress 0x99002359b21abb90d423469dd434aee1a3b80d0a5c67ebe33ab319a928cce9c65d6232806 14,decompress 0x349221a33d8d0fbc67e743390e19a360cc39c65afc328f317ad90bcdc85d91a2eaea 13,decompress 0x9900238db21c5b90e1234705d437d9a1bd110dd69c6e69e36fea1b5b18d9bb06c18435fb1 14,decompress 0x37e671bc0e0dd8806e42036d921b4bb0d99746c51e35d45182d90c0dc85f91a2faea 13,decompress 0x990023c1b21dfb90ee23476dd43b0fc1d7888ea1b474a5a3a0191cf0c8e63b872fac393a4 14,decompress 0x3b2181d7c18ead3474a8c3a2601ce7c0e6ea072d68390ef18ad90c4dc86191a30aea 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows240 : List ℕ := [decompress 0x990023f5b21f9b90fb2347d5d43e4861f1340f7f807b2543d74f1e9128f3dbc796683c569 14,decompress 0x3e7c51f1e08f71887b7aa3d4e81e8890f32cc7946e3c6ee192d90c8dc86391a31aea 13,decompress 0x4c801152d90a8dc85391a29aea14b4c0a467c51cda28889 9,decompress 0x2a12f94fb40a74f45367ea997894b982a57ab52685a91ea49e5ea4ecf12759a1390b89c7d44dd0526d83935e9c9a1e24cc01 19,decompress 0x15117ca81a053c7a29c3f54d3c4a60c152dd5a9442d497524f0402776d13a7009cd184e21b26e08936ba89a9ce4d0af 18,decompress 0x19d680cd9e8664fd32ef11952f8ca18264bab3208598eea4c216e60d36304e81819e0c06545fd5f2fd2317d504be0144cc01 19,decompress 0xcf97c679a03387a19a3f4cc3c4658c1327d599142cc7f526130b3066298238cc0922600292ffcd97e41cbe9085f0e9 18,decompress 0x1f92f8fc3407dcf43ec7e9f5788fa1827cfab3e4859f1ea4ef00e774eb3b9e19dbeb4ed55e765a73b0f79d725ceb4164cc01 19,decompress 0xf397c799a03ca7a1e43f4f198278bab3c2f11e042ceff527787f3bb679dc728edf4876b263b2a29d89c0ebc82758b9 18,decompress 0x2b32f958b40abcf455a7eaab78954982a9fab54a85aa3ea51fad28f8c547beba3c5e91dfaa8eb7e473e6238b091bf184cc01 19,decompress 0x15a17cac9a05607a2ae3f5563c4aa8c1551d5aa642d527528fc1147c4da3d7e91e4028edf54751ea39e811c71a8de2c 18,decompress 0x99802428be212d01083d0839fa419e220a60904eac81a1640ba9202a51004387ffa83fa46 14,decompress 0x150cf2a7e5853abea9b0a14cda2a5eb452b2c29356948c6a516f528878943cd0a105c507ea281d393f4149f60e4f4f1 18,decompress 0x1514f2a825853cbea9c0a14d5a2a62b452d2c2945694946a514402896d143700a15185061b2807393f0449f5d44f4af 18,decompress 0xcecb066d7d33214197b44cacf2652b43252c190568c746a634b73189b18b740c54f06272a310af987918c32826140a 18,decompress 0xcfcf267a58338be99a0a0cc5a265ab43272c191568c7c6a6370b3186298b38cc512262429311cd98741cc3108614e9 18,decompress 0xfccf27e2583eebe9f60a0fada27d2b43e72c1f2568f8c6a7c0073de759eef0cf6f5a7b2af3d6d39ea7bcf492e7a20b 18,decompress 0xf80fe7becf3dce51ede90f664c7ad453d5381e9904f417279e793cd2c1e55f4f205078eb43c52c1e1b44f02b477e35 18,decompress 0x159cf2ac65855ebeaad0a155da2aa6b454f2c2a556951c6a9216948e62a46f5d22af4913d5487bf242f3120d849038c 18,decompress 0x15a4f2aca58560beaae0a1565a2aaab45512c2a65695246a9201148e4da467e922c02911f54871ea42e8120f1a9022c 18,decompress 0x42a792132c1085f48385041ad120b5a10496081ab440a3515aa50ac43855fa82aa46 13,decompress 0x2c477d6170ab01fd57cb9abce555d552ae18c56e8aab5b44a75ea534f12999a14b0b8a57d45250529183947e9ca31e24cc01 19,decompress 0x16322ab15df587c2ac17f55fae6af79557754ab96315b5a25384029b6d14c700a5d1852a1b29208948ba8a39ce518af 18,decompress 0x2d74556abbeb4f855a2feacf5cd66f2ab2ea9592c62c7b44d416e69d3634ce81a59e0d265468d5f345231a1504d00144cc01 19,decompress 0x16c22ab59df5a9c2ad27f5682e6b3b9559954aca631645a26a30b34e629a638cd292269029347cd9a241cd0908680e9 18,decompress 0x2e945573bbeb97855c6feae15cd6ff2ab76a95b6c62d9b450480e820eb40fe1a06eb502d5e811a7406f7a0225d00c164cc01 19,decompress 0x17522aba1df5cdc2ae47f5712e6b83955bd54adc6316d5a28247f41167a077290374881726408a2a039c101482804b9 18,decompress 0x2fb4557cbbebdf855eafeaf35cd78f2abbea95dac62ebb4528ad2940c549feba4e5e926faa9337e497e624ab0924f184cc01 19,decompress 0x17e22abe9df5f1c2af67f57a2e6bcb955e154aee631765a2944114a04da4f7e927402935f54991ea4be812571a9262c 18,decompress 0x9980245d1522cef915e148a3fa44d73225ca911aa48831843ed121ca510d438867a842e46 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows270 : List ℕ := [decompress 0x162398b0a7958165abe1295e1eaaeb6f570072b78dd5aeea55ef52ac78955cd0aa05c54fea2a5d3951414a860e53cf1 18,decompress 0x16346eb15cc5873cac1b2d5f894af4f5577b7ab90395b6ea55c402ad6d155700aa51854e1b2a473951044a85d453caf 18,decompress 0x16bc6eb55cc5a73cad1b2d67894b34f5597b7ac903963eea6c4b73609b1af740d74f06b72a358af9ab918d52826a40a 18,decompress 0x16c46eb59cc5a93cad2b2d68094b38f5599b7aca039646ea6c70b360629af38cd71226b429359cd9ab41cd51086a4e9 18,decompress 0x174c6eb9dcc5cb3cae3b2d70894b7cf55bbb7adb0396ceea8480742275a10f0d07f5a83aaf41ad3a0c7bd0592e82a0b 18,decompress 0x17546eba1cc5cd3cae4b2d71094b80f55bdb7adc0396d6ea8487f42367a1072907f4883b2641aa2a0c9c105c82828b9 18,decompress 0x17dc6ebe5cc5ef3caf5b2d79894bc4f55dfb7aed03975eea969694b262a58f5d2baf495bd54abbf254f3129d8494b8c 18,decompress 0x17e46ebe9cc5f13caf6b2d7a094bc8f55e1b7aee039766ea968114b24da587e92bc02959f54ab1ea54e8129f1a94a2c 18,decompress 0x45e3722ce61159e48a59644c4a2247a911dbc8801c43f75162a50b043857fa82ba46 13,decompress 0x30d51185d84c25e860ff1b053e18180ac05ad5fd1bafd978b05ea57cf12bd9a15d0b8ae7d456d052b583959e9cac1e24cc01 19,decompress 0x187288c32c2614f4308f8d831f0c1005604d6b008dd7fcbc580402bf6d15e700aed185721b2b60895aba8ac9ce560af 18,decompress 0x31f5118ed84c6de8633f1b173e18a80ac4dad6211bb0f978dd16e6e536370e81b79e0db6546d55f369231b3504d90144cc01 19,decompress 0x190288c7ac2638f431af8d8c1f0c5805628d6b128dd88cbc6eb0b372629b838cdb9226d82936bcd9b441cd99086c8e9 18,decompress 0x33151197d84cb5e8657f1b293e19380ac95ad6471bb219790d80e868eb433e1a18eb50bd5e859a742af7a1425d09c164cc01 19,decompress 0x199288cc2c265cf432cf8d951f0ca00564cd6b248dd914bc86c7f43567a197290c74885f2642ca2a159c10a48284cb9 18,decompress 0x343511a0d84cfde867bf1b3b3e19c80acddad66b1bb3397931ad2988c54c3eba605e92ffaa97b7e4bbe625cb092df184cc01 19,decompress 0x1a2288d0ac2680f433ef8d9e1f0ce805670d6b368dd9a4bc98c114c44da617e93040297df54bd1ea5de812e71a96e2c 18,decompress 0x9980249144247611227a090fc6480f823e0291e6b48ec6e4725e236a511a4388cfa846246 14,decompress 0x1869b6c2fbb612053073bd8280ec0c74603d02fec517e9985a6f52d078967cd0b305c597ea2c9d3963414b160e584f1 18,decompress 0x1871b6c33bb614053083bd8300ec1074605d0300c517f9985a4402d16d167700b35185961b2c873963044b15d4584af 18,decompress 0x18f9b6c77bb636053193bd8b80ec5474627d0310c518799870cb73849b1c1740e04f06ff2a37caf9bd918de2826ec0a 18,decompress 0x1901b6c7bbb6380531a3bd8c00ec5874629d0312c518899870f0b384629c138ce01226fc2937dcd9bd41cde1086ece9 18,decompress 0x1989b6cbfbb65a0532b3bd9480ec9c7464bd0323c51909988900744675a22f0d10f5a882af43ed3a1e7bd0e92e8720b 18,decompress 0x1991b6cc3bb65c0532c3bd9500eca07464dd0324c51911988907f44767a2272910f488832643ea2a1e9c10ec82870b9 18,decompress 0x1a19b6d07bb67e0533d3bd9d80ece47466fd0335c51999989b1694d662a6af5d34af49a3d54cfbf266f3132d849938c 18,decompress 0x1a21b6d0bbb6800533e3bd9e00ece874671d0336c519a1989b0114d64da6a7e934c029a1f54cf1ea66e8132f1a9922c 18,decompress 0x490db247dd922028909de4800723e3a11ee808ee28470cc16aa50b443859fa82ca46 13,decompress 0x355139a9a3cd45c969f3b34da91a5b22d26d268e92b45024b95ea5c4f12e19a16f0b8b77d45b5052d98396be9cb51e24cc01 19,decompress 0x1ab09cd511e6a4e4b509d9a7548d319169569348495a30125c8402e36d170700b7d185ba1b2da0896cba8b59ce5a8af 18,decompress 0x367139b2a3cd8dc96c33b35fa91aeb22d6ed26b292b57024e616e72d36394e81c99e0e465471d5f38d231c5504e20144cc01 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows300 : List ℕ := [decompress 0x1b409cd991e6c8e4b629d9b0548d79916b96935a495ac0127330b396629ca38ce49227202938fcd9c641ce2908710e9 18,decompress 0x379139bba3cdd5c96e73b371a91b7b22db6d26d692b690251680e8b0eb457e1a2aeb514d5e8a1a744ef7a2625d12c164cc01 19,decompress 0x1bd09cde11e6ece4b749d9b9548dc1916dd6936c495b50128b47f45967a2b729157488a726450a2a279c113482894b9 18,decompress 0x27e1393ea3c9f1c94f73b27aa913cb229e2d24ee92a760253aad29d0c54e7eba725e938faa9c37e4dfe626eb0936f184cc01 19,decompress 0x14809ca3d1e51ce4a8d9d946548a2d9151569289495440129d4114e84da737e9394029c5f54e11ea6fe813771a9b62c 18,decompress 0x998024c44e2608f12f724974ec4b6a4258c892bb489524a4a409250a5127438937a849646 14,decompress 0x1aa9b0d4f716a354b4ff8da69b8d2f6e69306347c09a29185eef52f478979cd0bc05c5dfea2edd3975414ba60e5ccf1 18,decompress 0x1ab1b0d53716a554b50f8da71b8d336e69506348c09a31185ec402f56d179700bc5185de1b2ec73975044ba5d45ccaf 18,decompress 0x1b39b0d97716c754b61f8daf9b8d776e6b706359c09ab918754b73a8e81d34d8e94f07472a3a0af9cf918e72827340a 18,decompress 0x1b41b0d9b716c954b62f8db01b8d7b6e6b90635ac09ac1187570b3a8719d3314e9122744293a1cd9cf41ce7108734e9 18,decompress 0x1bc9b0ddf716eb54b73f8db89b8dbf6e6db0636bc09b49188d80746a75a34f0d19f5a8caaf462d3a307bd1792e8ba0b 18,decompress 0x1bd1b0de3716ed54b74f8db91b8dc36e6dd0636cc09b51188d87f46b67a3472919f488cb26462a2a309c117c828b8b9 18,decompress 0x143ad2a18c550beba845e941faaa0b7e503e6280b093ff189f8d84fbb8a7caa53dfc69e8dc4f3b72788313be049d88c 18,decompress 0x1481b0a3f7151d54a8df8d461b8a2f6e51506289c0944118a1c1150c4da857e942402a0df55051ea81e814071a9fe2c 18,decompress 0x4c4d8261b892faa4977c64b4dc259b712b830956044a48c172a50b84385bfa82da46 13,decompress 0x9980235bdc1ab698d42b869eb034af51a2788d0cd06785c33bea19bd38cc41465e0e328f1 14,decompress 0x348401a36d0d070067d1833a1b19a738cc04465dd4328af17bee0bcb4c5d95c2eb58 13,decompress 0x9980238fdc1c5698e12b8706b037cb71bc9b0dd7406e4f036f2a1b4af8d99186c28235c0a 14,decompress 0x37f0b1bc628dd38c6e12236c291b5cd8d941c6c10835ce9183ee0c0b4c5f95c2fb58 13,decompress 0x998023c3dc1df698ee2b876eb03b0071d6758eaf0c74f5a3a2af1ced38e67bc7292e3920b 14,decompress 0x3b07f1d7678ea72874f483a3261cea28e69c072c82390b918bee0c4b4c6195c30b58 13,decompress 0x998023f7dc1f9698fb2b87d6b03e5691f0628f7f5c7b2f43d7d51e9bf0f3f30795843c78c 14,decompress 0x3e4111f04d8f77e87b4023d5f51e91e8f3e807971a3c62c193ee0c8b4c6395c31b58 13,decompress 0x4cc01153ee0a8b4c5395c29b5814aa50a443851fa828a46 9,decompress 0x2a1f594fe44a763253707a99b894b904a5488527da291380fd0024f37a2766b13a59c9cc664e32d26eeb93690c9abb04d256 19,decompress 0x1517aca832253d1929c83d4d5c4a608252c44294ed1491c04f32f276e813a7249c9ae4e3c626ed49363189a8a24d003 18,decompress 0x1fa004cee4466e3233307997b88cafac6508232444190ed0c71c06139e30661182438c09e26022c2ffb997e10cbe9f45f1f4 19,decompress 0xcffac67b223391919a83ccc5c46588232644191ed0c79c06117c3072e982d24c0aea602862fe0297ef74bebc05f227 18,decompress 0x1fa004fcfac7e3223ef191f683cfadc47d0823e6441f2ed0f89c077be03bac69dcddcedf9e769ed3b37b1d8760eb9d4758f0 19,decompress 0xf3fac79b223cb191e483cf1904788883c3711e0ed0ef9c07787c3ba781dcc20edba4768f53b2a01d8bc8ebb127597e 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows330 : List ℕ := [decompress 0x2b3f5958e44abe3255b07aabb8954904a9c8854bda2a33811faf08fad547a4223c2f91d8d88eb1b47376238ead1b96e7e801 19,decompress 0x15a7acacb22561192ae83d565c4aa882550442a6ed1521c08feee47c8123d1191e3248ee0647558a394491c1a48de59 18,decompress 0xfd00242bd6213911088c883c1e41ae220a4110422081f68408e02024a10048c7f9863f909 14,decompress 0x150c3ca7df153b15a9b2fd4ce02a5fc852b1a293b95488485177a2886b14359ca14665072d280ec13f75c9f4864f656 18,decompress 0x15143ca81f153d15a9c2fd4d602a63c852d1a294b95490485172f288e8143724a11ae507c62802893f6a49f18c4f403 18,decompress 0xcebe266e2b3325f997c04cac3c653c83251a190b94c70486379e3186118b438c51e26262c311b998710cc31f4615f4 18,decompress 0xcfc3c679f13391599a2fccc60265bc83271a191b94c78486357c3192e98bd24c52ea6268631002987f74c33c061627 18,decompress 0xfcc3c7e1f13ef159f62fcfae027d3c83e71a1f2b94f88487c3e03dec69eeddcf6f9e7b1ed3d77b1ea760f49d47a0f0 18,decompress 0xf80f87bcf03dd841ed748f61ea7ad403d5791e9624f42fc79e1e3ccf89e58acf217e78fc83c51a1e1c04f05ca77c24 18,decompress 0x159c3cac5f155f15aad2fd55e02aa7c854f1a2a5b95518489217848f6aa462112297c9106c4878da42bb120f56900b7 18,decompress 0x15a43cac9f156115aae2fd56602aabc85511a2a6b9552048922ee48e8124611922b249120648758a42449209a490259 18,decompress 0x42a1e212f89088ac8397e41b0120be41048d081dca4082415a4a0ac48c559862a909 13,decompress 0x2c4ab1611b8b01f957d2fabcbb55d42aae13156ec12b5f94fd00253b7a29a6b14c59ca5c6652b2d292eb94890ca3bb051a56 19,decompress 0x163304b16ac5866e2c17e55fcbeaf6ed5770aab94c55b7ca53b2f29ae814c724a59ae52bc6292d4948318a38a251803 18,decompress 0x2d76096ad58b4cdc5a2fcacf97d66ddab2e1559298ac7f94fd0026a39e34e611a6438d29e26922c347b99a210cd09f4681f4 19,decompress 0x16c304b5aac5a86e2d27e5684beb3aed5990aaca4c5647ca6a17c34f2e9a6d24d2aea69286346029a2f74d0bc068227 18,decompress 0x2e960973d58b94dc5c6fcae197d6fddab76155b698ad9f9504fc08218d40fbba06f3d02bda812f6406ec2023a9009e07e801 19,decompress 0x175304ba2ac5cc6e2e47e5714beb82ed5bd0aadc4c56d7ca8247c41078207c21033a4814f5408a0203bc9013128057e 18,decompress 0x2fb6097cd58bdcdc5eafcaf397d78ddabbe155da98aebf9528af0942d549e4224e2f9268d89331b4977624aead2496e7e801 19,decompress 0x17e304beaac5f06e2f67e57a4bebcaed5e10aaee4c5767ca946ee4a08124f119273249360649958a4b449251a492659 18,decompress 0xfd00245d8222d561153708a3f244e5f225769118548826243fe521c4a10d48c8618642d09 14,decompress 0x1621e8b08a8581402beb755e670aebc8571b42b76515a94655f7a2ac6b15559caa46654f2d2a4ec15175ca848653e56 18,decompress 0x163328b14f4586542c1a015fdbaaf738577e42b9da15b14655f2f2ace8155724aa1ae54fc62a4289516a4a818c53c03 18,decompress 0x16bb28b54f45a6542d1a0167dbab3738597e42c9da1639466c79e360611af438d71e26b62c359b99ab10cd51f46a5f4 18,decompress 0x16c328b58f45a8542d2a01685bab3b38599e42cada1641466c57c3612e9afd24d72ea6b686358029abf74d53c06a627 18,decompress 0x174b28b9cf45ca542e3a0170dbab7f385bbe42dbda16c94684be0422c6a10ddd07f9e839ed41b7b20c761059d4828f0 18,decompress 0x175328ba0f45cc542e4a01715bab83385bde42dcda16d1468487c42278210c2107ba4838f541aa020cbc905b128297e 18,decompress 0x17db28be4f45ee542f5a0179dbabc7385dfe42edda175946969784b36aa582112b97c9586c4ab8da54bb129f56948b7 18,decompress 0x17e328be8f45f0542f6a017a5babcb385e1e42eeda17614696aee4b2812581192bb2495a064ab58a54449299a494a59 18,decompress 0x45d9422c7a1152a08a50044edd2259c111f20886d043ca31624a0b048c579862b909 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows360 : List ℕ := [decompress 0x30d90585a78c25a560ef0305a1181e8ac04f95fc512fde1cfd0025837a2be6b15e59caec665732d2b6eb95a90cacbb056256 19,decompress 0x187482c313c614d2b0878183508c13456047cb002897ff0e5832f2bee815e724ae9ae573c62b6d495a318ac8a256003 18,decompress 0x31f9058ea78c6da5632f0317a118ae8ac4cf96205130fe1cfd0026eb9e372611b8438db9e26da2c36bb99b410cd99f46c9f4 19,decompress 0x190482c793c638d2b1a7818c508c5b456287cb1228988f0e6e97c3732e9b8d24dbaea6da8636a029b4f74d9bc06ca27 18,decompress 0x33190597a78cb5a5656f0329a1193e8ac94f964651321e1d0dfc08698d433bba18f3d0bbda85af642aec2143a9099e07e801 19,decompress 0x199482cc13c65cd2b2c78195508ca34564c7cb242899170e86c7c43478219c210c3a485cf542ca0215bc90a31284d7e 18,decompress 0x343905a0a78cfda567af033ba119ce8acdcf966a51333e1d31af098ad54c2422602f92f8d897b1b4bb7625cead2d96e7e801 19,decompress 0x1a2482d093c680d2b3e7819e508ceb456707cb362899a70e98eee4c4812611193032497e064bd58a5d4492e1a496e59 18,decompress 0xfd002492412469e12269490bc04828423fa291e3e48e944473872364a11a48c8c98646109 14,decompress 0x186d9ac2d7861397b0729982886c0e8b60267afe1457ea385a77a2d06b16759cb34665972d2c8ec16375cb148658656 18,decompress 0x18759ac317861597b0829983086c128b60467b001457fa385a72f2d0e8167724b31ae597c62c8289636a4b118c58403 18,decompress 0x18fd9ac757863797b192998b886c568b62667b1014587a3870f9e384611c1438e01e26fe2c37db99bd10cde1f46edf4 18,decompress 0x19059ac797863997b1a2998c086c5a8b62867b1214588a3870d7c3852e9c1d24e02ea6fe8637c029bdf74de3c06ee27 18,decompress 0x198d9acbd7865b97b2b29994886c9e8b64a67b2314590a38893e0446c6a22ddd10f9e881ed43f7b21e7610e9d4870f0 18,decompress 0x19959acc17865d97b2c29995086ca28b64c67b24145912388907c44678222c2110ba4880f543ea021ebc90eb128717e 18,decompress 0x1a1d9ad057867f97b3d2999d886ce68b66e67b3514599a389b1784d76aa6a2113497c9a06c4cf8da66bb132f56990b7 18,decompress 0x1a259ad097868197b3e2999e086cea8b67067b361459a2389b2ee4d68126a11934b249a2064cf58a66449329a499259 18,decompress 0x492cd246bc122cbc9094c4804323f4591e33c8e8a24711c16a4a0b448c599862c909 13,decompress 0x355e85a9d98d44f369fd9b4d8b1a5d9ed27bb68f4c3457d4fd0025cb7a2e26b17059cb7c665bb2d2daeb96c90cb5bb05aa56 19,decompress 0x1ab742d52cc6a479b50ecda7458d32cf695ddb48a61a33ea5cb2f2e2e8170724b79ae5bbc62dad496c318b58a25a803 18,decompress 0x367e85b2d98d8cf36c3d9b5f8b1aed9ed6fbb6b34c3577d4fd0027339e396611ca438e49e27222c38fb99c610ce29f4711f4 19,decompress 0x1b4742d9acc6c879b62ecdb0458d7acf6b9ddb5aa61ac3ea7317c3972e9cad24e4aea7228638e029c6f74e2bc071227 18,decompress 0x379e85bbd98dd4f36e7d9b718b1b7d9edb7bb6d74c3697d516fc08b18d457bba2af3d14bda8a2f644eec2263a9129e07e801 19,decompress 0x1bd742de2cc6ec79b74ecdb9458dc2cf6ddddb6ca61b53ea8b47c4587822bc21153a48a4f5450a0227bc9133128957e 18,decompress 0x27ee853ed989f0f34f7d9a7a8b13cd9e9e3bb4ef4c2767d53aaf09d2d54e6422722f9388d89c31b4df7626eead3696e7e801 19,decompress 0x148742a3ecc51c79a8decd46458a2ecf515dda89a61443ea9d6ee4e881273119393249c6064e158a6f449371a49b659 18,decompress 0xfd0024c7a12616612f3cc977664b62c2596792beec955304a5f52504a12748c9318649509 14,decompress 0x1aabbad4ee96a28a34fcfda6ae8d2cd56925f347269a2b145ef7a2f46b17959cbc4665df2d2ecec17575cba4865ce56 18,decompress 0x1ab3bad52e96a48a350cfda72e8d30d56945f348269a33145ef2f2f4e8179724bc1ae5dfc62ec289756a4ba18c5cc03 18,decompress 0x1b3bbad96e96c68a361cfdafae8d74d56b65f359269abb147579e3a8871d3308e91e27462c3a1b99cf10ce71f4735f4 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows390 : List ℕ := [decompress 0x1b43bad9ae96c88a362cfdb02e8d78d56b85f35a269ac3147557c3a9a49d3974e92ea746863a0029cff74e73c073627 18,decompress 0x1bcbbaddee96ea8a373cfdb8ae8dbcd56da5f36b269b4b148dbe046ac6a34ddd19f9e8c9ed4637b230761179d48b8f0 18,decompress 0x1bd3bade2e96ec8a374cfdb92e8dc0d56dc5f36c269b53148d87c46a78234c2119ba48c8f5462a0230bc917b128b97e 18,decompress 0x143af0a1ad550a422842f9418d8a0b1b50376280ead3f96e9f9dd4fb74a7c4513de7e9e9744f26aa782f93b9349d98a 18,decompress 0x1483baa3ee951c8a28dcfd462e8a2cd55145f28926944314a1eee50c8128511942324a0e0650558a81449401a49fe59 18,decompress 0x4c5dd2617492f4509767e4b5742586a92b2f8951344a58a1724a0b848c5b9862d909 13,decompress 0xfd002358a01ab4a8d4c5069e6c34b7a1a26b0d059c67c6633b2d19aec0cc75c65c8632a56 14,decompress 0x34b2f1a2e80d0724679ae33bc619a288cc6a46598c3280317a500bca545de282eb36 13,decompress 0xfd00238ca01c54a8e1c507066c37f9e1bc610dd4386e1e236e2c1b5b98d910c6c1f435df4 14,decompress 0x37d7c1bd2e8ddd246e2ea36e861b4028d9f746c3c035e27182500c0a545fe282fb36 13,decompress 0xfd0023c0a01df4a8eec5076e6c3b3e01d6c68eaddc74f9e3a1ed1cf7b0e6760729d4390f0 14,decompress 0x3b07c1d6780eac2074ba43a0f51cea00e6bc872b123917e18a500c4a5461e2830b36 13,decompress 0xfd0023f4a01f94a8fbc507d66c3e5781f16a8f72107b17c3d46c1e98d8f3bb0797563c4b7 14,decompress 0x3e6ee1f0810f71187b3243d6061e9588f3448791a43c659192500c8a5463e2831b36 13,decompress 0x7e801152500a8a5453e2829b3614a4a0a448c5198628909 9,decompress 0x2a1f9d4fb20a740353692a993694ba0aa5425526caa916c0fd8024f0722769213ac4c9cd404e1f826ed89361cc9ae624d241 19,decompress 0x1517cea819053c01a9c4954d1b4a610552c12a94655493604f3a42778813a4b89cb204e21f26ebe136a2c9ab9e4d29a 18,decompress 0x1fb004ceb2066c0333292997368cafce6510532412990654c7360610c2307ca182320c0804600e22ff8417e4c8bedc65f189 19,decompress 0xcffce679903380199a494cc1b46590532612991654c7b6061123307a8982510c0eaa603eb2ff8117ebc0be8ae5f3d8 18,decompress 0x1fb004fcfce7e1903ee019f6494fa9b47d1053e6129f2654f8b60779633babd1dc7aceddae76b823b28d1d8824ebd8675a78 19,decompress 0xf3fce799903ca019e4494f1a0a788253c26d1e0654efb6077aa33bb1a1dcec8edd2876a623b3149d8cf0ebec07590a 18,decompress 0x2b3f9d58b20abc0355a92aab36954a0aa9c2554acaaa36c11fb468f95147b4323c3151dc3c8eba5472cc2384451b9f47ec01 19,decompress 0x15a7ceac99056001aae495561b4aa90555012aa6655523608fefe47cffa3d4e11e7288ed40474caa39f3d1c17c8dd92 18,decompress 0xfd80242be7212c810800c83a4a418da20a8290409481b2a409b02038610062c7f9143fada 14,decompress 0x1508fca7fc553b57a9bcf14c94ea5d2a52ba229306948d0c5147228892143c4ca1540505f82819893f6c49f0e64f641 18,decompress 0x1510fca83c553d57a9ccf14d14ea612a52da22940694950c517a4289881434b8a13205061f280e793f5f09f5164f69a 18,decompress 0xcef8a66eaf3339e19729cca8fc6512a325a2190068c750c634c2319ca18b320c5004624e2311841874c8c35c661589 18,decompress 0xcf8fc67bc53395799acf0cc14e6592a327a2191068c7d0c63523319a898b510c56aa627eb31181187bc0c30ae617d8 18,decompress 0xfc8fc7e3c53ef579f6cf0fa94e7d12a3e7a21f2068f8d0c7c1633debd1ee7acf6dae7b3823d68d1ea824f4d867a278 18,decompress 0xf85467be343ddd91eda50f64c47ae293d59e1e9d80f421479c7e3cde29e5abcf267878d2a3c5a21e129cf003477e86 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows420 : List ℕ := [decompress 0x1598fcac7c555f57aadcf15594eaa52a54fa22a506951d0c921a348ea8a46a192298a9121e487d2a4266120a22900fa 18,decompress 0x15a0fcacbc556157aaecf15614eaa92a551a22a60695250c922fe48effa464e122f2891140486caa42f3d2097c90192 18,decompress 0x4287e213e2908abc83e78418a720a95104d108183440a8615b860ac62c559142aada 13,decompress 0x2c4eb1616feb00a957c36abca415d0a6ae0f056e6aab5d2cfd8025387229a9214cc4ca5d40529f8292d89481cca3e6251a41 19,decompress 0x1631aab17ac587bfac12a55f8daaf69057629ab93c15b69653ba429b8814c4b8a5b2052a1f292be148a2ca3b9e51a9a 18,decompress 0x2d73556af58b4f7f5a254acf1b566d20b2c53592782c7d2cfd8026a0c234fca1a6320d2804690e2347841a24c8d0dc668189 19,decompress 0x16c1aab5bac5a9bfad22a5680dab3a9059829aca3c1646966a12334fa89a6510d2eaa693eb347811a2bc0d08ae683d8 18,decompress 0x2e935573f58b977f5c654ae11b56fd20b74535b6782d9d2d04ac68217a40ef5a06b5d02f048111a40704a02b0d00cf07ec01 19,decompress 0x1751aaba3ac5cdbfae42a5710dab82905bc29adc3c16d696826a34111a207ec9035288166240914a03cf1016c08050a 18,decompress 0x2fb3557cf58bdf7f5ea54af31b578d20bbc535da782ebd2d28b469415149f4324e31526c3c933a5496cc24a445249f47ec01 19,decompress 0x17e1aabebac5f1bfaf62a57a0dabca905e029aee3c176696946fe4a0ffa4f4e12772893540498caa4bf3d2517c92592 18,decompress 0xfd80245cd522dd6115dfc8a15244c6d2254811114c881e043f4b21d8610d62c8611442eda 14,decompress 0x1620eab09f4580c52beda55e4dcaeb9d571362b76055ab2a55c722ac92155c4caa54054df82a5989516c4a80e653e41 18,decompress 0x163302b1475586fa2c16295fed2af66e577ceab99b15b32a55fa42ad881554b8aa32054e1f2a4e79515f0a851653e9a 18,decompress 0x16bb02b54755a6fa2d162967ed2b366e597ceac99b163b2a6c4c2361ca1af320d70046b4e2359841ab4c8d55c66a589 18,decompress 0x16c302b58755a8fa2d2629686d2b3a6e599ceaca9b16432a6c523361a89af510d76aa6b7eb359811abbc0d50ae6a7d8 18,decompress 0x174b02b9c755cafa2e362970ed2b7e6e5bbceadb9b16cb2a84963422bd2107ad07dae83b8241a8d20c82505d8682a78 18,decompress 0x175302ba0755ccfa2e4629716d2b826e5bdceadc9b16d32a84aa34231a210ec907d2883a6241b14a0ccf105ec08290a 18,decompress 0x17db02be4755eefa2f562979ed2bc66e5dfceaed9b175b2a969a34b2a8a58a192b98a95a1e4abd2a5466129a22948fa 18,decompress 0x17e302be8755f0fa2f66297a6d2bca6e5e1ceaee9b17632a96afe4b2ffa584e12bf28959404aacaa54f3d2997c94992 18,decompress 0x45d8122c3a9157d08a31444f6922537111e74884d843d95163860b062c579142bada 13,decompress 0x30db3985a78c255c60e8130532d81c44c07e55fdb72fd1b4fd802580722be9215ec4caed40571f82b6d895a1ccace6256241 19,decompress 0x18759cc313c614ae30840983196c1222605f2b00db97f8da583a42bf8815e4b8aeb205721f2b6be15aa2cacb9e5629a 18,decompress 0x31fb398ea78c6d5c6328131732d8ac44c4fe5621b730f1b4fd8026e8c2373ca1b8320db8046d8e236b841b44c8d9dc66c989 19,decompress 0x19059cc793c638ae31a4098c196c5a22629f2b12db9888da6e923373a89b8510dbeaa6dbeb36b811b4bc0d98ae6cbd8 18,decompress 0x331b3997a78cb55c6568132932d93c44c97e5647b73211b50dac68697a432f5a18b5d0bf048591a42b04a14b0d09cf07ec01 19,decompress 0x19959ccc13c65cae32c40995196ca22264df2b24db9910da86ea34351a219ec90c52885e6242d14a15cf10a6c084d0a 18,decompress 0x343b39a0a78cfd5c67a8133b32d9cc44cdfe566bb73331b531b46989514c3432603152fc3c97ba54bacc25c4452d9f47ec01 19,decompress 0x1a259cd093c680ae33e4099e196cea22671f2b36db99a0da98efe4c4ffa614e13072897d404bccaa5df3d2e17c96d92 18,decompress 0xfd802492ce2469e12257090a04480cb23f1111ef948eedc4706d2378611a62c8c914462da 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows450 : List ℕ := [decompress 0x186bf0c2d786124e30710182dbcc0ef96026eafe6dd7edc05a4722d092167c4cb3540595f82c9989636c4b10e658641 18,decompress 0x1873f0c31786144e308101835bcc12f96046eb006dd7fdc05a7a42d1881674b8b33205961f2c8e79635f0b15165869a 18,decompress 0x18fbf0c75786364e3191018bdbcc56f96266eb106dd87dc070cc2385ca1c1320e00046fce237d841bd4c8de5c66ed89 18,decompress 0x1903f0c79786384e31a1018c5bcc5af96286eb126dd88dc070d23385a89c1510e06aa6ffeb37d811bdbc0de0ae6efd8 18,decompress 0x198bf0cbd7865a4e32b10194dbcc9ef964a6eb236dd90dc089163446bd2227ad10dae8838243e8d21e8250ed8687278 18,decompress 0x1993f0cc17865c4e32c101955bcca2f964c6eb246dd915c0892a34471a222ec910d288826243f14a1ecf10eec08710a 18,decompress 0x1a1bf0d057867e4e33d1019ddbcce6f966e6eb356dd99dc09b1a34d6a8a6aa193498a9a21e4cfd2a6666132a22990fa 18,decompress 0x1a23f0d09786804e33e1019e5bcceaf96706eb366dd9a5c09b2fe4d6ffa6a4e134f289a1404cecaa66f3d3297c99192 18,decompress 0x491f8246bc12227090880482de23f7c91e3748eb6e472e016b860b462c599142cada 13,decompress 0x3551d1a9a60d47ea69fd9b4dbf9a5954d254968ec9b45784fd8025c8722e292170c4cb7d405b9f82dad896c1ccb5e625aa41 19,decompress 0x1ab0e8d51306a5f5350ecda75fcd30aa694a4b4864da33c25cba42e3881704b8b7b205ba1f2dabe16ca2cb5b9e5aa9a 18,decompress 0x3671d1b2a60d8fea6c3d9b5fbf9ae954d6d496b2c9b57784fd802730c2397ca1ca320e4804720e238f841c64c8e2dc671189 19,decompress 0x1b40e8d99306c9f5362ecdb05fcd78aa6b8a4b5a64dac3c273123397a89ca510e4eaa723eb38f811c6bc0e28ae713d8 18,decompress 0x3791d1bba60dd7ea6e7d9b71bf9b7954db5496d6c9b6978516ac68b17a456f5a2ab5d14f048a11a44f04a26b0d12cf07ec01 19,decompress 0x1bd0e8de1306edf5374ecdb95fcdc0aa6dca4b6c64db53c28b6a34591a22bec9155288a66245114a27cf1136c08950a 18,decompress 0x27e1d13ea609f3ea4f7d9a7abf93c9549e1494eec9a767853ab469d1514e74327231538c3c9c3a54decc26e445369f47ec01 19,decompress 0x1480e8a3d3051df528decd465fca2caa514a4a8964d443c29d6fe4e8ffa734e1397289c5404e0caa6ff3d3717c9b592 18,decompress 0xfd8024c4742609812ffa8977664b6fe2585512b524953264a5e12518612762c93114496da 14,decompress 0x1aa94cd4f706a36bb4fcfda68d4d2e3b69238b47e3da29865ec722f492179c4cbc5405ddf82ed989756c4ba0e65ce41 18,decompress 0x1ab14cd53706a56bb50cfda70d4d323b69438b48e3da31865efa42f5881794b8bc3205de1f2ece79755f0ba5165ce9a 18,decompress 0x1b394cd97706c76bb61cfdaf8d4d763b6b638b59e3dab986754c23a8641d3e50e9004744e23a1841cf4c8e75c673589 18,decompress 0x1b414cd9b706c96bb62cfdb00d4d7a3b6b838b5ae3dac186755233a8a21d3d44e96aa747eb3a1811cfbc0e70ae737d8 18,decompress 0x1bc94cddf706eb6bb73cfdb88d4dbe3b6da38b6be3db49868d96346abd2347ad19dae8cb824628d23082517d868ba78 18,decompress 0x1bd14cde3706ed6bb74cfdb90d4dc23b6dc38b6ce3db51868daa346b1a234ec919d288ca6246314a30cf117ec08b90a 18,decompress 0x143b46a195150b4328431541c3ca0ba5502cc2804453f9f49f8a64fbb827cb5d3de7e9e86a4f31da781c53bf1e9d8c3 18,decompress 0x14814ca3f7051d6ba8dcfd460d4a2e3b51438a89e3d44186a1efe50cffa854e142728a0d40504caa81f3d4017c9fd92 18,decompress 0x4c4a6261b812fb5c9767e4b46a2591d92b1c49571e4a4c3173860b862c5b9142dada 13,decompress 0xfd802359371aa7d8d4a6c69e2c348721a2920d0c4c67d40339f819b988cc6c4658e632a41 14,decompress 0x34ba41a3880d04b867b2033a1f19ae78cc5f065d1632a9a17a9b8bc3ec5dd362eb16 13,decompress 0xfd80238d371c47d8e1a6c7062c37cc21bdca0dd3206e00436ce21b5840d94c86c5c635d89 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows480 : List ℕ := [decompress 0x37d231bda88dd5106e6aa36feb1b5810d9bc06c0ae35fd81829b8c03ec5fd362fb16 13,decompress 0xfd8023c1371de7d8eea6c76e2c3b1631d6bd0ea7ac74dae3a3821ce8d0e682472d8639278 14,decompress 0x3b2a31d71a0eaec874d283a2621cf148e6cf072ec03910a18a9b8c43ec61d3630b16 13,decompress 0xfd8023f5371f87d8fba6c7d62c3e5a31f0a88f7a187b18a3d61e1e9d28f3660792223c4fa 14,decompress 0x3e6fe1f0ff8f74e07b7283d5401e8ca8f3f3c7917c3c5921929b8c83ec63d3631b16 13,decompress 0x7ec011529b8a83ec53d3629b1614b860a462c5191428ada 9,decompress 0x2a14354fd60a741e53741a99e8d4bf2ea558a527e6a91274fe8024f0fe2762093a3909c8ba4e23526fae136d589a9fa4d2de 19,decompress 0x15121aa82b053c0f29ca0d4d746a639752cc5294f354913a4f1c02772d93ae549cd804e37b26f93136a489adde4d1d2 18,decompress 0x1fd004ced6066c1e33341997e8ccaa1a65397324c5190f34c713a613723071e982350c0a2a601762fe6897e528bebb85f2d9 19,decompress 0xcfa1a67ab03380f19aa0ccc74665b97326c5191f34c793a6113a306359822d8c0ca0603f02fe9017e858be8345f21b 18,decompress 0x1fd004fca1a7e2b03ee0f1f6a0cfaf467d3973e6c51f2f34f893a77a3f3ba969dc8b0edf50769423b3cd9d8714ebd8275b71 19,decompress 0xf3a1a79ab03ca0f1e4a0cf1f2e7898a3c3d19e0f34ef93a778c63baa89dce44edb2e768cb3b25b1d8f84ebfbc75ae2 18,decompress 0x2b343558d60abc1e55b41aabe8d54f2ea9d8a54be6aa32751fa288fafc47baaa3c4b11dd308eb19473ee2382d11bc1a7f401 19,decompress 0x15a21aacab05600f2aea0d56746aab97550c52a6f355213a8fe3c47cc123d0251e20e8ec53475362393f91c3aa8dc25 18,decompress 0xfe8024290d2135810807883d0641ba320bcb90462881f9a4089d203489008707fc163f9b8 14,decompress 0x1509e6a7dc153b9829ba514ccd0a5c6a52b91a93e5548e40514fe28820943390a10ba506352807e93fd709f6ac4f6de 18,decompress 0x1511e6a81c153d9829ca514d4d0a606a52d91a94e5549640515c02892d943e54a15805077b2817793fc989f5244f5d2 18,decompress 0xceb8266f303334a1979a0ca9e66506a32591990e54c7640637723191e98b350c522a6257631068987528c33b8616d9 18,decompress 0xcf9e6679c13399819aa50cc4d06586a32791991e54c7e406353a3183598b2d8c54a0627f031090187858c30346161b 18,decompress 0xfc9e67e1c13ef981f6a50facd07d06a3e7919f2e54f8e407c23f3de969ee8b0f6f507b1423d7cd9ea714f4d827a371 18,decompress 0xf818c7bd513ddc89ed65cf61967acb63d5f09e9f78f45c479cf33cce09e5cc0f252878c6a3c5919e19a0f072a77f20 18,decompress 0x1599e6ac5c155f982ada5155cd0aa46a54f91aa5e5551e409211448f7e246d5522a58912984878ca42f71209689020d 18,decompress 0x15a1e6ac9c1561982aea51564d0aa86a55191aa6e55526409223c48ec124602522a0e91053487362423f920baa90025 18,decompress 0x428f3212e0908cc083d2841a6820a35104c8c81f2a40b2015b488ac87055c162a9b8 13,decompress 0x2c4b6d61262b019957dc1abcd4d5d300ae27156e342b5c24fe802538fe29a2094c390a58ba52a35293ae148d58a39fa51ade 19,decompress 0x1630d0b16db58698ac16655ff06af753576c02b99c55b612539c029b2d94ce54a5d8052b7b29393148a48a3dde519d2 18,decompress 0x2d71a16adb6b4d315a2ccacfe0d66ea6b2d8059338ac7c24fe8026a37234f1e9a6350d2a2a69176346689a2528d0bb8682d9 19,decompress 0x16c0d0b5adb5a898ad266568706b3b53598c02ca9c5646126a13a34e359a62d8d2ca0693f0346901a2858d08346821b 18,decompress 0x2e91a173db6b95315c6ccae1e0d6fea6b75805b738ad9c2504c7e8212d40f16206ea102a848139b406e2a02b0500ee27f401 19,decompress 0x1750d0ba2db5cc98ae466571706b83535bcc02dc9c56d612824c6410a8a07e450332e814cb4085b203f85017bc806e2 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows510 : List ℕ := [decompress 0x2fb1a17cdb6bdd315eaccaf3e0d78ea6bbd805db38aebc2528a28942fc49faaa4e4b126d3093319497ee24a2d124c1a7f401 19,decompress 0x17e0d0beadb5f098af66657a706bcb535e0c02ee9c5766129463c4a0c124f0252720e934534993624b3f9253aa92425 18,decompress 0xfe80245c6822d6d9154c48a33244f83225a9911600884e243f0921d4890d8708641642db8 14,decompress 0x1624b6b0b6b581ad2becb55e008aea9d57008ab78915ae3a55cfe2ac20955390aa0ba54e352a47e951d70a86ac53ede 18,decompress 0x163448b165b587b5ac1d695fe5aaf4045774eab90455b63a55dc02ad2d955e54aa58054f7b2a577951c98a852453dd2 18,decompress 0x16bc48b565b5a7b5ad1d6967e5ab34045974eac904563e3a6c7723611e9af350d722a6b576358689ab528d53b86a6d9 18,decompress 0x16c448b5a5b5a9b5ad2d696865ab38045994eaca0456463a6c53a360359af2d8d74a06b7f0358901ab858d50346a61b 18,decompress 0x174c48b9e5b5cbb5ae3d6970e5ab7c045bb4eadb0456ce3a84a3f42296a108b107f508394241bcda0c71505d8282b71 18,decompress 0x175448ba25b5cdb5ae4d697165ab80045bd4eadc0456d63a848c6422a8a10e4507b2e838cb41a5b20cf8505fbc82ae2 18,decompress 0x17dc48be65b5efb5af5d6979e5abc4045df4eaed04575e3a969144b37e258d552ba5895a984ab8ca54f712996894a0d 18,decompress 0x17e448bea5b5f1b5af6d697a65abc8045e14eaee0457663a96a3c4b2c12580252ba0e958534ab362543f929baa94825 18,decompress 0x45e2422d2d915dac8a6b444f2d22402111a748802243f1d163488b087057c162b9b8 13,decompress 0x30d8f585dbac26a360f03b05ddd81adcc044d5fd062fdf18fe802580fe2be2095e390ae8ba572352b7ae15ad58ac9fa562de 19,decompress 0x18747ac32dd61551b0881d836eec116e60426b008317ff8c581c02bf2d95ee54aed805737b2b79315aa48acdde561d2 18,decompress 0x31f8f58edbac6ea363303b17ddd8aadcc4c4d6210630ff18fe8026eb723731e9b8350dba2a6d97636a689b4528d9bb86cad9 19,decompress 0x19047ac7add63951b1a81d8c6eec596e62826b1283188f8c6e93a372359b82d8dbca06dbf036a901b4858d98346ca1b 18,decompress 0x3318f597dbacb6a365703b29ddd93adcc944d64706321f190dc7e8692d43316218ea10ba8485b9b42ae2a14b0509ee27f401 19,decompress 0x19947acc2dd65d51b2c81d956eeca16e64c26b248319178c86cc6434a8a19e450c32e85ccb42c5b215f850a7bc84ee2 18,decompress 0x3438f5a0dbacfea367b03b3bddd9cadccdc4d66b06333f1931a2898afc4c3aaa604b12fd3097b194bbee25c2d12dc1a7f401 19,decompress 0x1a247ad0add68151b3e81d9e6eece96e67026b368319a78c98e3c4c4c12610253020e97c534bd3625d3f92e3aa96c25 18,decompress 0xfe8024923d2476e922a8c90c0e4837723eb711e1348ec18473c62374891a8708cc16461b8 14,decompress 0x18689ec2f0261274b0749582af6c0e6d603562fe4197ec065a4fe2d020967390b30ba596352c87e963d70b16ac586de 18,decompress 0x18709ec330261474b08495832f6c126d605563004197fc065a5c02d12d967e54b35805977b2c977963c98b1524585d2 18,decompress 0x18f89ec770263674b194958baf6c566d6275631041987c0670f723851e9c1350e022a6fd7637c689bd528de3b86eed9 18,decompress 0x19009ec7b0263874b1a4958c2f6c5a6d6295631241988c0670d3a384359c12d8e04a06fff037c901bd858de0346ee1b 18,decompress 0x19889ecbf0265a74b2b49594af6c9e6d64b5632341990c068923f44696a228b110f508814243fcda1e7150ed8287371 18,decompress 0x19909ecc30265c74b2c495952f6ca26d64d5632441991406890c6446a8a22e4510b2e880cb43e5b21ef850efbc872e2 18,decompress 0x1a189ed070267e74b3d4959daf6ce66d66f5633541999c069b1144d77e26ad5534a589a2984cf8ca66f71329689920d 18,decompress 0x1a209ed0b0268074b3e4959e2f6cea6d671563364199a4069b23c4d6c126a02534a0e9a0534cf362663f932baa99025 18,decompress 0x4904f247811223a490a4a4817b23f3691eab08ea0c4720316b488b487059c162c9b8 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows540 : List ℕ := [decompress 0x355a45a98e2d459469eb034da41a5860d26e668f8fb45360fe8025c8fe2e220970390b78ba5ba352dbae16cd58b59fa5aade 19,decompress 0x1ab522d50716a4ca350581a7520d303069573348c7da31b05c9c02e32d970e54b7d805bb7b2db9316ca48b5dde5a9d2 18,decompress 0x367a45b28e2d8d946c2b035fa41ae860d6ee66b38fb57360fe802733723971e9ca350e4a2a7217638e689c6528e2bb8712d9 19,decompress 0x1b4522d98716c8ca362581b0520d78306b97335ac7dac1b07313a396359ca2d8e4ca0723f038e901c6858e28347121b 18,decompress 0x379a45bb8e2dd5946e6b0371a41b7860db6e66d78fb6936116c7e8b12d4571622aea114a848a39b44ee2a26b0512ee27f401 19,decompress 0x1bd522de0716ecca374581b9520dc0306dd7336cc7db51b08b4c6458a8a2be451532e8a4cb4505b227f85137bc896e2 18,decompress 0x27ea453e8e29f1944f6b027aa413c8609e2e64ef8fa763613aa289d2fc4e7aaa724b138d309c3194dfee26e2d136c1a7f401 19,decompress 0x148522a3c7151cca28d58146520a2c3051573289c7d441b09d63c4e8c12730253920e9c4534e13626f3f9373aa9b425 18,decompress 0xfe8024c6912603892f650972c04b6902581812bb989563e4a4d82514892787093416495b8 14,decompress 0x1aaef0d4d126a36234f9b1a6f2cd2c5a692f5b47019a2a9a5ecfe2f420979390bc0ba5de352ec7e975d70ba6ac5cede 18,decompress 0x1ab6f0d51126a5623509b1a772cd305a694f5b48019a329a5edc02f52d979e54bc5805df7b2ed77975c98ba5245cdd2 18,decompress 0x1b3ef0d95126c7623619b1aff2cd745a6b6f5b59019aba9a757723a86a1d38f4e922a745763a0689cf528e73b8736d9 18,decompress 0x1b46f0d99126c9623629b1b072cd785a6b8f5b5a019ac29a7553a3a85b1d31ace94a0747f03a0901cf858e70347361b 18,decompress 0x1bcef0ddd126eb623739b1b8f2cdbc5a6daf5b6b019b4a9a8da3f46a96a348b119f508c942463cda3071517d828bb71 18,decompress 0x1bd6f0de1126ed623749b1b972cdc05a6dcf5b6c019b529a8d8c646aa8a34e4519b2e8c8cb4625b230f8517fbc8bae2 18,decompress 0x143a28a1afc50baaa844b141d30a0b19503ee2802d13fc1a9fb784fa8927cb113dcd89eb964f22d2787ad3b80c9d94d 18,decompress 0x1486f0a3d1251d6228d9b14672ca2c5a514f5a890194429aa1e3c50cc12850254220ea0c53505362813f9403aa9fc25 18,decompress 0x4c7782608912fb10974d84b7962582d12b7ac9500c4a54d173488b88705bc162d9b8 13,decompress 0xfe80235ac71aba48d42246987a348fe1a2208d0390678ba33a3519a7e8ccd7065eac32ade 14,decompress 0x349c01a32d8d0e5467d8033b7b19b778ccc9865d24329d217b638bcd245d9122e83d 13,decompress 0xfe80238ec71c5a48e12247007a37f721bd1e8dd3506e22a36d761b4688d95286c3b835ed9 14,decompress 0x37d3a1bc358dd2d86e4a036ff01b4900d98586c03435e1b183638c0d245f9122f83d 13,decompress 0xfe8023c2c71dfa48ee2247687a3b23f1d6968ea8b074f503a1421cfcd8e671472d8239371 14,decompress 0x3b0c61d6a88eae4474b2e3a0cb1ce5b0e6f8472fbc392e218b638c4d24619123083d 13,decompress 0xfe8023f6c71f9a48fb2247d07a3e5141f17e0f7d547b2583d6981e98c8f3f70791683c60d 14,decompress 0x3e63c1f0c10f70247b20e3d4531e9360f33f8793aa3c425193638c8d24639123183d 13,decompress 0x7f401153638a8d24539122983d14b488a487051c16289b8 9,decompress 0x2a140d4fbaaa752e536f1a99dc14bbaaa571552673a91f18ff0024f1332772e93a8789cba24e12f26f0b9362849aed84d15e 19,decompress 0x151206a81d553c9729c78d4d6e0a61d552d8aa9439d4978c4f383277b713aca09cbda4e37526f2f9364c89aab64d031 18,decompress 0x1fe004cebaa66d2e332f1997dc0caa06651d53258a99039cc778c612e830753182abcc0844602392ff1597ed2cbec665f079 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows570 : List ℕ := [decompress 0xcfa06679d53389719a78ccc6e0659d53278a99139cc7f8c6106b3065f1826fcc0aee601dc2fe0117ea6cbecfa5f05f 18,decompress 0x1fe004fca067e1d53ee971f678cfaee07d1d53e78a9f239cf8f8c7792a3ba4e9dc72cede1a768dc3b2769d8c08eb91475a6e 19,decompress 0xf3a06799d53ca971e478cf1baa78b153c3b81e039ceff8c77b1a3bbed9dc1f0eda2876ac53b2421d84a8ebb06758a6 18,decompress 0x2b340d58baaabd2e55af1aabdc154baaa9f1554a73aa3f191faca8faab47a3123c7051dc968ebd1472dc2387051bcba7f801 19,decompress 0x15a206ac9d5560972ae78d566e0aa9d55518aaa639d5278c8feb847cb0a3d4291e1f28eec0475c92399f11c53e8dcce 18,decompress 0xff00242903212ea9084b883bc641b7020aea904c54819ce40bc6203b19005447fa123fbc3 14,decompress 0x150ae2a7dcf53b1129b85d4c94aa5e7c52a4e2933f948f20515332892e943878a13a25052f281b613f85c9f1424f55e 18,decompress 0x1512e2a81cf53d1129c85d4d14aa627c52c4e2943f94972051783289b7143ca0a13da50775280ad93f97c9f2644f431 18,decompress 0xceb9e66e223330b997294caae26527c3244e1903f8c7720636e83195318babcc50446263931115987d2cc346661479 18,decompress 0xcfae2679cf3391119a85ccc14a65a7c3264e1913f8c7f206346b3185f18b6fcc52ee625dc31001187a6cc34fa6145f 18,decompress 0xfcae27e1cf3ef111f685cfa94a7d27c3e64e1f23f8f8f207c12a3de4e9ee72cf6e1a7b0dc3d6769eac08f49147a26e 18,decompress 0xf86347bfdb3dc3e1ed450f658a7ac843d4951e960cf414c79d713cce79e5888f242e78e7c3c44e1e1294f01fc77f90 18,decompress 0x159ae2ac5cf55f112ad85d5594aaa67c54e4e2a53f951f209216548f55a4618922b829124b487e8a426e120b829025d 18,decompress 0x15a2e2ac9cf561112ae85d5614aaaa7c5504e2a63f952720922b848eb0a46429229f2912c0487c92429f120d3e900ce 18,decompress 0x42971212e790888883c2e418a520b3e104270819fc40b9015bb18ac54455a122abc3 13,decompress 0x2c4dad61170b024d57cf62bcb8d5d1e4ae07a56e3a2b57f4ff0025393329b2e94c878a5ba25292f2930b948284a3ed85195e 19,decompress 0x1630e8b176b5865c2c19355fbd8af6e3576792b91e95b3fa53b8329bb714cca0a5bda52b752932f9484c8a3ab651831 18,decompress 0x2d71d16aed6b4cb85a326acf7b166dc6b2cf25923d2c77f4ff0026a2e834f531a6abcd284469239347159a2d2cd0c6668079 19,decompress 0x16c0e8b5b6b5a85c2d2935683d8b3ae3598792ca1e9643fa6a06b34e5f1a66fcd2aee691dc346011a2a6cd0cfa6805f 18,decompress 0x2e91d173ed6b94b85c726ae17b16fdc6b74f25b63d2d97f504a548209d40ee5a06c35029b8810ed4078120222900cdc7f801 19,decompress 0x1750e8ba36b5cc5c2e4935713d8b82e35bc792dc1e96d3fa8271a411eda071f103228816c5408422034a901306804a6 18,decompress 0x2fb1d17ced6bdcb85eb26af37b178dc6bbcf25da3d2eb7f528aca942ab49e3124e70526c96933d1496dc24a70524cba7f801 19,decompress 0x17e0e8beb6b5f05c2f69357a3d8bcae35e0792ee1e9763fa946b84a0b0a4f429271f2936c0499c924b9f12553e924ce 18,decompress 0xff00245c7422db59152e08a49a44dec225719113c8880f443dfd21db190d5448621242fc3 14,decompress 0x16279ab097b58062abedfd5e30cae83b57049ab77215a88255d332ad2e955878aa3a254d2f2a5b615185ca814253d5e 18,decompress 0x163390b17cd586bdac13155fefeaf5865761dab924d5b08255f832adb7155ca0aa3da54f752a4ad95197ca826453c31 18,decompress 0x16bb90b57cd5a6bdad131567efeb35865961dac924d638826c6e8361531afabcd70446b639359159abd2cd54666a479 18,decompress 0x16c390b5bcd5a8bdad2315686feb39865981daca24d640826c46b3605f1af6fcd72ee6b5dc358011aba6cd54fa6a45f 18,decompress 0x174b90b9fcd5cabdae331570efeb7d865ba1dadb24d6c8828492a4224ea1072d07e1a838dc41a76a0cc090591482a6e 18,decompress 0x175390ba3cd5ccbdae4315716feb81865bc1dadc24d6d08284b1a423eda101f107a2883ac541a4220c4a905b06828a6 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows600 : List ℕ := [decompress 0x17db90be7cd5eebdaf531579efebc5865de1daed24d75882969654b355a581892bb8295a4b4abe8a546e129b8294a5d 18,decompress 0x17e390bebcd5f0bdaf63157a6febc9865e01daee24d7608296ab84b2b0a584292b9f295ac04abc92549f129d3e948ce 18,decompress 0x45dc822de69155ec8a18a44f7f224c31110ec8812643c41163b18b054457a122bbc3 13,decompress 0x30d76585bcac276d60e0eb058d981be4c04ac5fc992fd4d8ff002581332bf2e95e878aeba25712f2b70b95a284aced85615e 19,decompress 0x1873b2c31e5615b6b080758346cc11f2604563004c97fa6c583832bfb715eca0aebda573752b72f95a4c8acab656031 18,decompress 0x31f7658ebcac6f6d6320eb178d98abe4c4cac6209930f4d8ff0026eae8373531b8abcdb8446da3936b159b4d2cd9c666c879 19,decompress 0x1903b2c79e5639b6b1a0758c46cc59f2628563124c988a6c6e86b3725f1b86fcdbaee6d9dc36a011b4a6cd9cfa6c85f 18,decompress 0x33176597bcacb76d6560eb298d993be4c94ac646993214d90da548689d432e5a18c350b9b8858ed42b8121422909cdc7f801 19,decompress 0x1993b2cc1e565db6b2c0759546cca1f264c563244c99126c86f1a435eda191f10c22885ec542c422154a90a30684ca6 18,decompress 0x343765a0bcacff6d67a0eb3b8d99cbe4cdcac66a993334d931aca98aab4c2312607052fc9697bd14badc25c7052dcba7f801 19,decompress 0x1a23b2d09e5681b6b3e0759e46cce9f2670563364c99a26c98eb84c4b0a61429301f297ec04bdc925d9f12e53e96cce 18,decompress 0xff002491d9246f2922db49083a4823623ef911e2b08ea6447136237b191a5448ca12463c3 14,decompress 0x186a22c2e0e6122830792982e2ac0c336030a2fe2657eba05a5332d12e967878b33a25952f2c9b616385cb11425855e 18,decompress 0x187222c320e614283089298362ac10336050a3002657fba05a7832d1b7167ca0b33da597752c8ad96397cb126458431 18,decompress 0x18fa22c760e636283199298be2ac54336270a31026587ba070ee8385531c1abce00446fe3937d159bdd2cde4666ec79 18,decompress 0x190222c7a0e6382831a9298c62ac58336290a31226588ba070c6b3845f1c16fce02ee6fddc37c011bda6cde4fa6ec5f 18,decompress 0x198a22cbe0e65a2832b92994e2ac9c3364b0a32326590ba08912a4464ea2272d10e1a880dc43e76a1ec090e9148726e 18,decompress 0x199222cc20e65c2832c9299562aca03364d0a324265913a08931a447eda221f110a28882c543e4221e4a90eb06870a6 18,decompress 0x1a1a22d060e67e2833d9299de2ace43366f0a33526599ba09b1654d755a6a18934b829a24b4cfe8a666e132b829925d 18,decompress 0x1a2222d0a0e6802833e9299e62ace8336710a3362659a3a09b2b84d6b0a6a429349f29a2c04cfc92669f132d3e990ce 18,decompress 0x491112470712214090c944831523e1991e8508e932471d016bb18b454459a122cbc3 13,decompress 0x3551a5a9e66d45d669ee0b4d53da5dded269f68f9eb45ec8ff0025c9332e32e970878b7ba25b92f2db0b96c284b5ed85a95e 19,decompress 0x1ab0d2d53336a4eb350705a729ed32ef6954fb48cf5a37645cb832e3b7170ca0b7bda5bb752db2f96c4c8b5ab65a831 18,decompress 0x3671a5b2e66d8dd66c2e0b5f53daedded6e9f6b39eb57ec8ff002732e8397531caabce48447223938f159c6d2ce2c6671079 19,decompress 0x1b40d2d9b336c8eb362705b029ed7aef6b94fb5acf5ac7647306b3965f1ca6fce4aee721dc38e011c6a6ce2cfa7105f 18,decompress 0x3791a5bbe66dd5d66e6e0b7153db7ddedb69f6d79eb69ec916a548b09d456e5a2ac35149b88a0ed44f8122622912cdc7f801 19,decompress 0x1bd0d2de3336eceb374705b929edc2ef6dd4fb6ccf5b57648b71a459eda2b1f1152288a6c5450422274a913306894a6 18,decompress 0x27e1a53ee669f1d64f6e0a7a53d3cdde9e29f4ef9ea76ec93aaca9d2ab4e63127270538c969c3d14dedc26e70536cba7f801 19,decompress 0x1480d2a3f3351ceb28d7054629ea2eef5154fa89cf5447649d6b84e8b0a73429391f29c6c04e1c926f9f13753e9b4ce 18,decompress 0xff0024c4692619992f758973824b54f2597792ba7c9567a4a7b2251b192754493212497c3 14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows630 : List ℕ := [decompress 0x1aab7cd4dcb6a2f234f8f5a6f32d2d116927fb47d99a283a5ed332f52e979878bc3a25dd2f2edb617585cba1425cd5e 18,decompress 0x1ab37cd51cb6a4f23508f5a7732d31116947fb48d99a303a5ef832f5b7179ca0bc3da5df752ecad97597cba2645cc31 18,decompress 0x1b3b7cd95cb6c6f23618f5aff32d75116b67fb59d99ab83a756e83a9579d3a98e9044746393a1159cfd2ce746673479 18,decompress 0x1b437cd99cb6c8f23628f5b0732d79116b87fb5ad99ac03a7546b3a8df9d32f8e92ee745dc3a0011cfa6ce74fa7345f 18,decompress 0x1bcb7cdddcb6eaf23738f5b8f32dbd116da7fb6bd99b483a8d92a46a4ea3472d19e1a8c8dc46276a30c09179148ba6e 18,decompress 0x1bd37cde1cb6ecf23748f5b9732dc1116dc7fb6cd99b503a8db1a46beda341f119a288cac5462422304a917b068b8a6 18,decompress 0x143acaa1aab50a3128470541c96a0bd1502dc2807053fcba9f9be4fae5a7c7913dc7a9eb994f288a783fd3becc9d81d 18,decompress 0x14837ca3dcb51cf228d8f546732a2d115147fa89d994403aa1eb850cb0a85429421f2a0ec0505c92819f14053e9fcce 18,decompress 0x4c5be260e592f7909747a4b7992588892b3fc956cc4a41d173b18b85445ba122dbc3 13,decompress 0xff00235a2c1aa698d437c69b50349331a32e8d087867ba23392f19bb60cc85c659423295e 14,decompress 0x34b831a3b70d0ca067bda33b7519aad8cc97c65a643283117b160bc34c5d9be2e9a8 13,decompress 0xff00238e2c1c4698e137c7035037ee81bd530ddabc6e04436e391b5158d9d2c6c46635c79 14,decompress 0x37c6b1bc5f0dd6fc6e2ee36ddc1b4010d9a6c6c4fa35c5f183160c034c5f9be2f9a8 13,decompress 0xff0023c22c1de698ee37c76b503b12a1d64e8ea72c74e1a3a0dc1ce768e6c08729143926e 14,decompress 0x3b31a1d7ed8ea1f074a283a2c51ce420e64a872b06390a618b160c434c619be309a8 13,decompress 0xff0023f62c1f8698fb37c7d3503e5651f1558f71887b3823d64b1e9e88f36e0793823c65d 14,decompress 0x3e6b81f0b08f74287b1f23d6c01e9c90f39f07953e3c4ce193160c834c639be319a8 13,decompress 0x7f801153160a834c539be299a814bb18a454451a1228bc3 9,decompress 0x2a1b394fbaca77565376ba99b894beb6a54a352781a91990fe0024f36a2771a13aae89cf7c4e1f926f41936b109acac4d1c4 19,decompress 0x15159ca81d653dab29cb5d4d5c4a635b52c51a94c0d494c84f2f32761f93a3589ca944e1d226f8a136ba09a8f84d090 18,decompress 0x1fc004cebac66f563336b997b88cad9c6535b32451990c0cc74c8613d530766182914c0f64603a82ff9e17e134beaca5f22d 19,decompress 0xcfd9c679d6339ab19ab5ccc5c465b5b32651991c0cc7cc8613c730789982590c0edc6036d2ffa017eb68bec185f3cb 18,decompress 0x1fc004fcd9c7e1d63efab1f6b5cfadc47d35b3e6519f2c0cf8cc877a733baa49dc634ed8327686a3b3351d8e88ebaea75bb0 19,decompress 0xf3d9c799d63cbab1e4b5cf1eb6788a33c3711e0c0cefcc877ac53bb2d9dc2acedcbe76aa93b3921d89b8ebd9a75967 18,decompress 0x2b3b3958bacabf5655b6baabb8954eb6a9ca354b81aa39911fd1c8fa1d47bbca3c7351dce28ebe7472dba38dd11b9087f001 19,decompress 0x15a59cac9d6561ab2aeb5d565c4aab5b55051aa6c0d524c88fdde47cf123d62d1e7b48efc14754c2398a11c2ee8de78 18,decompress 0xfe00242ace212eb108d5883dae41ae220bad90428c81e0640a64202919001907f9d03f85e 14,decompress 0x1509d8a7cfb53b9ea9b17d4ce02a5e0152b7ea939c548dd65176a2891a143ae8a177c505f92812b13fa0c9f5884f5c4 18,decompress 0x1511d8a80fb53d9ea9c17d4d602a620152d7ea949c5495d6516f32881f943358a1294505d22803e13fc509f5d04f490 18,decompress 0xce9f666f3d3322f997c04ca9d8652013257e9909c4c75d6637d53196618b914c5764627a83119e187134c32ca6162d 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows660 : List ℕ := [decompress 0xcf9d8678fb3399e99a17ccc60265a013277e9919c4c7dd6637c73198998b590c56dc6276d311a0187b68c3418617cb 18,decompress 0xfc9d87e0fb3ef9e9f617cfae027d2013e77e9f29c4f8dd67c2733dea49ee634f68327b06a3d7351eae88f4aea7a3b0 18,decompress 0xf858a7be5b3dc559ed97cf65527af243d5371e9b34f42ce79cec3cc7d9e5cf4f20be78e013c57e9e1c04f04e277eeb 18,decompress 0x1599d8ac4fb55f9eaad17d55e02aa60154f7eaa59c551dd69228e48f0ea46de522b9a91271487f3a426dd20ee890084 18,decompress 0x15a1d8ac8fb5619eaae17d56602aaa015517eaa69c5525d6921de48ef124662d22fb4913c14874c2428a120aee90278 18,decompress 0x428ec2127d908cf4838be41b0120b00904bf481ce240aeb15a918ac190559d02a85e 13,decompress 0x2c485d6116eb00cf57d132bc3a55d750ae05d56eb8ab502cfe00253b6a29b1a14cae8a5f7c529f929341948b10a3cac519c4 19,decompress 0x1632e2b16175865bac133d5fc4caf4e9577d42b91755b01653af329a1f94c358a5a94529d22938a148ba0a38f851890 18,decompress 0x2d75c56ac2eb4cb75a267acf899669d2b2fa85922eac702cfe0026a3d534f661a6914d2f64693a83479e1a2134d0aca6822d 19,decompress 0x16c2e2b5a175a85bad233d6844cb38e9599d42ca175640166a3c734f899a6590d2edc6936d347a01a2b68d0c18683cb 18,decompress 0x2e95c573c2eb94b75c667ae18996f9d2b77a85b62ead902d04ce68214940ec6a06065028d48126a407d12025d500f607f001 19,decompress 0x1752e2ba2175cc5bae433d7144cb80e95bdd42dc1756d016826c54112da072ad034be816a9409922039b90159a80567 18,decompress 0x2fb5c57cc2ebdcb75ea67af3899789d2bbfa85da2eaeb02d28d1c9421d49fbca4e73526ce2933e7496dba4add1249087f001 19,decompress 0x17e2e2bea175f05baf633d7a44cbc8e95e1d42ee17576016945de4a0f124f62d277b4937c14994c24b8a1252ee92678 18,decompress 0xfe00245d7122d0b9152dc8a19e44e2622474911ea0880ba43c0b21c9190d190861d042c5e 14,decompress 0x162598b0a0d5812d2bef515e1c0aeba9571f2ab73195aa1e55f6a2ad1a155ae8aa77c54df92a52b151a0ca858853dc4 18,decompress 0x16318cb16cc58706ac19695ffa8af4e0577d4ab9f955b21e55ef32ac1f955358aa29454dd22a43e151c50a85d053c90 18,decompress 0x16b98cb56cc5a706ad196967fa8b34e0597d4ac9f9563a1e6c7d5361661af914d77646b7a83599e1ab134d52ca6a62d 18,decompress 0x16c18cb5acc5a906ad2969687a8b38e0599d4acaf956421e6c7c7361899af590d76dc6b76d359a01abb68d54186a7cb 18,decompress 0x17498cb9ecc5cb06ae396970fa8b7ce05bbd4adbf956ca1e84a73422a4a10635078328386a41b3520ce8905aea82bb0 18,decompress 0x17518cba2cc5cd06ae4969717a8b80e05bdd4adcf956d21e84ac54232da102ad07cbe83aa941b9220c9b905d9a82967 18,decompress 0x17d98cbe6cc5ef06af596979fa8bc4e05dfd4aedf9575a1e96a8e4b30ea58de52bb9a95a714abf3a546dd29ee894884 18,decompress 0x17e18cbeacc5f106af69697a7a8bc8e05e1d4aeef957621e969de4b2f125862d2bfb495bc14ab4c2548a129aee94a78 18,decompress 0x45cc622d661158348a4b444fd422470111ea4887ca43d0f162918b0190579d02b85e 13,decompress 0x30de2d85b5ec25ff60efcb0523d81de0c05375fc602fde80fe0025836a2bf1a15eae8aef7c571f92b74195ab10accac561c4 19,decompress 0x187716c31af614ffb087e58311ec12f06049bb003017ff40582f32be1f95e358aea94571d22b78a15aba0ac8f856090 18,decompress 0x31fe2d8eb5ec6dff632fcb1723d8ade0c4d376206030fe80fe0026ebd5373661b8914dbf646dba836b9e1b4134d9aca6ca2d 19,decompress 0x190716c79af638ffb1a7e58c11ec5af06289bb1230188f406ebc7373899b8590dbedc6db6d36ba01b4b68d9c186cbcb 18,decompress 0x331e2d97b5ecb5ff656fcb2923d93de0c953764660321e810dce686949432c6a180650b8d485a6a42bd12145d509f607f001 19,decompress 0x199716cc1af65cffb2c7e59511eca2f064c9bb243019174086ec54352da192ad0c4be85ea942d922159b90a59a84d67 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows690 : List ℕ := [decompress 0x343e2da0b5ecfdff67afcb3b23d9cde0cdd3766a60333e8131d1c98a1d4c3bca607352fce297be74badba5cdd12d9087f001 19,decompress 0x1a2716d09af680ffb3e7e59e11eceaf06709bb363019a74098dde4c4f126162d307b497fc14bd4c25d8a12e2ee96e78 18,decompress 0xfe0024938b246d79227fc90bf24808f23f7811e4dc8e980473a02369191a1908c9d04605e 14,decompress 0x186ee8c2f8061320b0785182accc0eb9603c9afe1817ed905a76a2d11a167ae8b377c595f92c92b163a0cb1588585c4 18,decompress 0x1876e8c338061520b08851832ccc12b9605c9b001817fd905a6f32d01f967358b3294595d22c83e163c50b15d058490 18,decompress 0x18fee8c778063720b198518baccc56b9627c9b1018187d9070fd5385661c1914e07646ffa837d9e1bd134de2ca6ee2d 18,decompress 0x1906e8c7b8063920b1a8518c2ccc5ab9629c9b1218188d9070fc7385899c1590e06dc6ff6d37da01bdb68de4186efcb 18,decompress 0x198ee8cbf8065b20b2b85194accc9eb964bc9b2318190d9089273446a4a22635108328806a43f3521ee890eaea873b0 18,decompress 0x1996e8cc38065d20b2c851952ccca2b964dc9b2418191590892c54472da222ad10cbe882a943f9221e9b90ed9a87167 18,decompress 0x1a1ee8d078067f20b3d8519daccce6b966fc9b3518199d909b28e4d70ea6ade534b9a9a2714cff3a666dd32ee899084 18,decompress 0x1a26e8d0b8068120b3e8519e2ccceab9671c9b361819a5909b1de4d6f126a62d34fb49a3c14cf4c2668a132aee99278 18,decompress 0x49374247c012290490c284816623f5c91ee4c8e8c0472c816a918b4190599d02c85e 13,decompress 0x355fc1a997ed44d069e1bb4d2d5a5924d27aa68f963454b0fe0025cb6a2e31a170ae8b7f7c5b9f92db4196cb10b5cac5a9c4 19,decompress 0x1ab7e0d50bf6a4683500dda716ad3092695d5348cb1a32585caf32e21f970358b7a945b9d22db8a16cba0b58f85a890 18,decompress 0x367fc1b297ed8cd06c21bb5f2d5ae924d6faa6b3963574b0fe002733d5397661ca914e4f64723a838f9e1c6134e2aca7122d 19,decompress 0x1b47e0d98bf6c8683620ddb016ad78926b9d535acb1ac258733c7397899ca590e4edc7236d38fa01c6b68e2c18713cb 18,decompress 0x379fc1bb97edd4d06e61bb712d5b7924db7aa6d7963694b116ce68b149456c6a2a065148d48a26a44fd12265d512f607f001 19,decompress 0x1bd7e0de0bf6ec683740ddb916adc0926ddd536ccb1b52588b6c54592da2b2ad154be8a6a9451922279b91359a89567 18,decompress 0x27efc13e97e9f0d04f61ba7a2d53c9249e3aa4ef962764b13ad1c9d21d4e7bca7273538ce29c3e74dedba6edd1369087f001 19,decompress 0x1487e0a3cbf51c6828d0dd4616aa2c92515d5289cb1442589d5de4e8f127362d397b49c7c14e14c26f8a1372ee9b678 18,decompress 0xfe0024c7f02605f92f3409706e4b4b52584912bea8956584a52c25091927190931d04945e 14,decompress 0x1aaea6d4e5e6a3ba34f37da6e9ed2e0e69382b47c41a2f8e5ef6a2f51a179ae8bc77c5ddf92ed2b175a0cba5885cdc4 18,decompress 0x1ab6a6d525e6a5ba35037da769ed320e69582b48c41a378e5eef32f41f979358bc2945ddd22ec3e175c50ba5d05cc90 18,decompress 0x1b3ea6d965e6c7ba36137dafe9ed760e6b782b59c41abf8e757d53a9229d3b30e9764747a83a19e1cf134e72ca7362d 18,decompress 0x1b46a6d9a5e6c9ba36237db069ed7a0e6b982b5ac41ac78e757c73a8b21d3c4ce96dc7476d3a1a01cfb68e7418737cb 18,decompress 0x1bcea6dde5e6ebba37337db8e9edbe0e6db82b6bc41b4f8e8da7346aa4a34635198328c86a46335230e8917aea8bbb0 18,decompress 0x1bd6a6de25e6edba37437db969edc20e6dd82b6cc41b578e8dac546b2da342ad19cbe8caa9463922309b917d9a8b967 18,decompress 0x143d1ca1a1d50bbca8473541ce2a0be7502dba80dd13f9089fb534fb2f27cdd13d9be9eb4f4f307278c153be209dbc7 18,decompress 0x1486a6a3e5e51dba28d37d4669ea2e0e51582a89c414478ea1dde50cf128562d427b4a0fc15054c2818a1402ee9fe78 18,decompress 0x4c7532612f12fdd0971be4b74f2590712bc14956204a7c7172918b81905b9d02d85e 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows720 : List ℕ := [decompress 0xfe002359b71ab230d4a9c69ce234b6a1a31a0d0ae867f7c339f919b2b0cca0c65d88329c4 14,decompress 0x34af31a21f8d035867a94339d219a3e0ccc5065dd03289017adb8bc9185dd4e2ea71 13,decompress 0xfe00238db71c5230e1a9c704e237fd51bd660dd9146e76436fa81b59e0d91346c2ca35e2d 14,decompress 0x37fc71bd898dd5906e6dc36f6d1b5a00d9b686c41835fcb182db8c09185fd4e2fa71 13,decompress 0xfe0023c1b71df230eea9c76ce23b2731d6a48ea634748323a06a1cf350e6e8872aea393b0 14,decompress 0x3b2c51d72d8ea2ac74cbe3a2a91cf920e69b872d9a3916718adb8c491861d4e30a71 13,decompress 0xfe0023f5b71f9230fba9c7d4e23e68e1f10e8f7de47b39a3d6711e9f38f36dc796e83c484 14,decompress 0x3e5de1f0f10f762c7b7b43d7c11e94c0f38a0792ee3c678192db8c891863d4e31a71 13,decompress 0x7f001152db8a891853d4e29a7114a918a4190519d02885e 9,decompress 0x2a1fbd4fbc0a7744536c8299d494beb4a566c5277c2918ccff8024f150277c813a30c9c8884e37726f32936cf49acda4d038 19,decompress 0x1517dea81e053da229c6414d6a4a635a52d36294be1494664f0fb2760813ac0c9cc724e13926e049365549aa384d0fa 18,decompress 0x1ff004cebc066f44332c8197d48cafde6535a32536190be0c7466610b8307379826c8c0f62600972ffc017ef80beb645f22f 19,decompress 0xcffde679e0339a219a640cc6a465b5a32736191be0c7c666111430739982918c0f78600792ff0697eb9cbef245f266 18,decompress 0x1ff004fcfde7e1e03efa21f6640faea47d35a3e7361f2be0f8c6677a723bb6d1dc96cedbd876b253b2ff9d8868ebd48758ba 19,decompress 0xf3fde799e03cba21e4640f1eb478a6c3c3a91e0be0efc6677b433bbb89dcc70ed992768033b3479d8078ebe3e75b53 18,decompress 0x2b3fbd58bc0abf4455ac82abd4954eb4a9e6c54b7c2a38cd1fd528fa4047a69a3cbd51ddb68e83e47230a385011baa87fc01 19,decompress 0x15a7deac9e0561a22ae641566a4aab5a551362a6be1524668fcb747d1da3dd751e5368eed24743ca391311c0628ddd2 18,decompress 0xff80242bef212f0108d1083b2041b5220bad1049b081df040a3320208100d447fa9e3f8c4 14,decompress 0x1509c6a7c9553b73a9bcc54ce2ca5c8552a09a93b1548cca51550289c814330ca1088507772813693f9949f67a4f438 18,decompress 0x1511c6a809553d73a9ccc54d62ca608552c09a94b15494ca514fb28808143c0ca1472505392808e13f0249f2aa4f4fa 18,decompress 0xce92a66ee733398997c58ca9c66508532409990b14c74ca634b83193798b6c8c576262497311c0187f80c33646162f 18,decompress 0xcf9c6678953397399acc4cc62c6588532609991b14c7cca635143193998b918c57786247931106987b9cc372461666 18,decompress 0xfc9c67e0953ef739f6cc4fae2c7d0853e6099f2b14f8cca7c2723df6d1ee96cf6bd87b3253d6ff9ea868f4d487a0ba 18,decompress 0xf86867bf713dd8e1ed324f60067ae8f3d40f1e9c7cf46a679ce33cc4a9e5b9cf266278c853c4099e1c58f058a77e65 18,decompress 0x1599c6ac49555f73aadcc555e2caa48554e09aa5b1551cca922a948f2024634d22dea912db4861f24218520a8090154 18,decompress 0x15a1c6ac89556173aaecc55662caa88555009aa6b15524ca920b748f1da46d7522d36912d24863ca4213120862901d2 18,decompress 0x428e32124a908b9c83e6241b1620a4290404c81d8a40a6515a080acd4455a9e2a8c4 13,decompress 0x2c46d161548b00aa57cf8abc6bd5d112ae31456f1e2b5a54ff8025395029bc814c30ca588852b7729332948cf4a3cda51838 19,decompress 0x163478b15b4587522c12a95fbe2af5af57644ab9c515b52a538fb29a0814cc0ca5c725293929204948554a3a38518fa 18,decompress 0x2d78f16ab68b4ea45a2552cf7c566b5eb2c895938a2c7a54ff8026a0b834f379a66c8d2f6269097347c01a2f80d0b646822f 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows750 : List ℕ := [decompress 0x16c478b59b45a9522d22a9683e2b39af59844acac516452a6a11434f399a6918d2f7869079347069a2b9cd0f2468266 18,decompress 0x2e98f173b68b96a45c6552e17c56fb5eb74895b78a2d9a5504ce4822da40f2da067b102e4a811ff4070d202a91009747fc01 19,decompress 0x175478ba1b45cd522e42a9713e2b81af5bc44adcc516d52a82743411b8a07c71031928140340947a030790163e80753 18,decompress 0x2fb8f17cb68bdea45ea552f37c578b5ebbc895db8a2eba5528d529424049e69a4ebd526db69303e49630a4a50124aa87fc01 19,decompress 0x17e478be9b45f1522f62a97a3e2bc9af5e044aeec517652a944b74a11da4fd7527536936d24983ca4b13125062925d2 18,decompress 0xff80245e3c22cda115a908a15444df1224d79112248862843e9521c0810dd448629e42cc4 14,decompress 0x162690b08ba5814cabe8655e766aeab0570b12b7f915ad6655d502adc815530caa08854f772a536951994a867a53c38 18,decompress 0x1637c8b17485865d2c1a655fc32af7b3577582b95895b56655cfb2ac08155c0caa47254d392a48e151024a82aa53cfa 18,decompress 0x16bfc8b57485a65d2d1a6567c32b37b3597582c958963d666c4b8361379af6c8d77626b497359c01abf80d53646a62f 18,decompress 0x16c7c8b5b485a85d2d2a6568432b3bb3599582ca589645666c514361399af918d77786b479359069abb9cd57246a666 18,decompress 0x174fc8b9f485ca5d2e3a6570c32b7fb35bb582db5896cd6684a724236d21096d07bd883b2541affa0c86905d48828ba 18,decompress 0x1757c8ba3485cc5d2e4a6571432b83b35bd582dc5896d56684b43423b8a10c71079928380341b47a0c07905e3e82b53 18,decompress 0x17dfc8be7485ee5d2f5a6579c32bc7b35df582ed58975d6696aa94b32025834d2bdea95adb4aa1f25418529a8094954 18,decompress 0x17e7c8beb485f05d2f6a657a432bcbb35e1582ee58976566968b74b31da58d752bd3695ad24aa3ca5413129862949d2 18,decompress 0x45fe422da41152e88a53244e19225d9911ac0882c443eb3162080b0d4457a9e2b8c4 13,decompress 0x30d39d85a9ac249b60eafb051d181caec04b25fd0d2fd51cff802581502bfc815e30cae888573772b73295acf4accda56038 19,decompress 0x1871cec314d6144db0857d830e8c1257604593008697fa8e580fb2be0815ec0caec72571392b60495a554aca38560fa 18,decompress 0x31f39d8ea9ac6c9b632afb171d18acaec4cb26210d30f51cff8026e8b8373379b86c8dbf626d89736bc01b4f80d9b646ca2f 19,decompress 0x1901cec794d6384db1a57d8c0e8c5a576285931286988a8e6e914373399b8918dbf786d87936b069b4b9cd9f246ca66 18,decompress 0x33139d97a9acb49b656afb291d193caec94b26470d32151d0dce486ada4332da187b10be4a859ff42b0d214a91099747fc01 19,decompress 0x1991cecc14d65c4db2c57d950e8ca25764c593248699128e86f43435b8a19c710c19285c0342d47a150790a63e84f53 18,decompress 0x34339da0a9acfc9b67aafb3b1d19ccaecdcb266b0d33351d31d5298a404c269a60bd52fdb69783e4ba30a5c5012daa87fc01 19,decompress 0x1a21ced094d6804db3e57d9e0e8cea57670593368699a28e98cb74c51da61d753053697ed24bc3ca5d1312e06296dd2 18,decompress 0xff802490e7246a692226c90abe4807423f2b91e2c88ec34471472360811ad448ca9e460c4 14,decompress 0x186820c2d99612f3b0721982fc8c0e42603cf2fe4357e97c5a5502d1c816730cb3088597772c936963994b167a58438 18,decompress 0x187020c3199614f3b08219837c8c1242605cf3004357f97c5a4fb2d008167c0cb3472595392c88e163024b12aa584fa 18,decompress 0x18f820c7599636f3b192198bfc8c5642627cf3104358797c70cb8385379c16c8e07626fc9737dc01bdf80de3646ee2f 18,decompress 0x190020c7999638f3b1a2198c7c8c5a42629cf3124358897c70d14385399c1918e07786fc7937d069bdb9cde7246ee66 18,decompress 0x198820cbd9965af3b2b21994fc8c9e4264bcf3234359097c892724476d22296d10bd88832543effa1e8690ed48870ba 18,decompress 0x199020cc19965cf3b2c219957c8ca24264dcf3244359117c89343447b8a22c71109928800343f47a1e0790ee3e87353 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows780 : List ℕ := [decompress 0x1a1820d059967ef3b3d2199dfc8ce64266fcf3354359997c9b2a94d72026a34d34dea9a2db4ce1f26618532a8099154 18,decompress 0x1a2020d0999680f3b3e2199e7c8cea42671cf3364359a17c9b0b74d71da6ad7534d369a2d24ce3ca6613132862991d2 18,decompress 0x49010246cc92279c9090c483e423f2111ee788ea1a470be16a080b4d4459a9e2c8c4 13,decompress 0x355a05a9a42d447869e55b4d331a59e4d277a68e61b453f0ff8025c9502e3c817030cb78885bb772db3296ccf4b5cda5a838 19,decompress 0x1ab502d51216a43c3502ada7198d30f2695bd34830da31f85c8fb2e208170c0cb7c725b9392da0496c554b5a385a8fa 18,decompress 0x367a05b2a42d8c786c255b5f331ae9e4d6f7a6b261b573f0ff802730b8397379ca6c8e4f627209738fc01c6f80e2b647122f 19,decompress 0x1b4502d99216c83c3622adb0198d78f26b9bd35a30dac1f873114397399ca918e4f787207938f069c6b9ce2f2471266 18,decompress 0x379a05bba42dd4786e655b71331b79e4db77a6d661b693f116ce48b2da4572da2a7b114e4a8a1ff44f0d226a91129747fc01 19,decompress 0x1bd502de1216ec3c3742adb9198dc0f26ddbd36c30db51f88b743459b8a2bc71151928a40345147a270791363e89753 18,decompress 0x27ea053ea429f0784f655a7a3313c9e49e37a4ee61a763f13ad529d2404e669a72bd538db69c03e4de30a6e50136aa87fc01 19,decompress 0x148502a3d2151c3c28d2ad46198a2cf2515bd28930d441f89d4b74e91da73d75395369c6d24e03ca6f131370629b5d2 18,decompress 0xff8024c6812609092f1e0971564b4cc2587912bde8951864a4fc25008127d449329e494c4 14,decompress 0x1aaaf4d4c286a2ff34f319a6ab6d2ec269216b478eda2efa5ed502f5c817930cbc0885df772ed36975994ba67a5cc38 18,decompress 0x1ab2f4d50286a4ff350319a72b6d32c269416b488eda36fa5ecfb2f408179c0cbc4725dd392ec8e175024ba2aa5ccfa 18,decompress 0x1b3af4d94286c6ff361319afab6d76c26b616b598edabefa754b83a8d91d39bce9762744973a1c01cff80e73647362f 18,decompress 0x1b42f4d98286c8ff362319b02b6d7ac26b816b5a8edac6fa755143a9231d39cce9778744793a1069cfb9ce772473666 18,decompress 0x1bcaf4ddc286eaff373319b8ab6dbec26da16b6b8edb4efa8da7246b6d23496d19bd88cb25462ffa3086917d488b8ba 18,decompress 0x1bd2f4de0286ecff374319b92b6dc2c26dc16b6c8edb56fa8db4346bb8a34c71199928c80346347a3007917e3e8bb53 18,decompress 0x143d52a1a4050a69a84bd541db6a083e50230a805013faa89f97a4fa1427c7f93d98c9e95b4f3612780b53bc769db7d 18,decompress 0x1482f4a3c2851cff28d319462b6a2ec251416a898ed446faa1cb750d1da85d7542536a0ed25043ca81131400629fdd2 18,decompress 0x4c57a2601412f7f89718c4b55b2596112b0b4954764a77d172080b8d445ba9e2d8c4 13,decompress 0xff8023588e1abf50d40b069f88349501a3c80d030c6788833b7719b368cc99465e7a32838 14,decompress 0x348fb1a2080d0c0c67c723393919a8e0cc02465aaa328fa17a470bcfa85d8582ebc4 13,decompress 0xff80238c8e1c5f50e10b07078837cb81bd378dd6c86e76236c971b5c00d9f806c36435e2f 14,decompress 0x37d141bd398dd9186e77836c791b5068d9b9c6c72435e66182470c0fa85f8582fbc4 13,decompress 0xff8023c08e1dff50ee0b076f883b2721d76d0ea96c74bd83a3251ceff8e686872d48390ba 14,decompress 0x3b3431d7b88eac70749923a0031cf478e607872e3e3935318a470c4fa86185830bc4 13,decompress 0xff8023f48e1f9f50fb0b07d7883e6a91f1200f734c7b5ea3d6db1e81f0f3184792803c554 14,decompress 0x3e4b71f11d8f7d747b5363d6d21e83c8f3130790623c5d2192470c8fa86385831bc4 13,decompress 0x7fc01152470a8fa85385829bc414a080a4d4451a9e288c4 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows810 : List ℕ := [decompress 0x2a14a54ffbca755d53611a998a54bd04a568c52746291431000024f2cd276f693a3989ccb84e17f26f44936b649ad5e4d14a 19,decompress 0x151252a83de53caea9c08d4d452a628252d46294a31492184f39b2770513af6c9ce904e30b26f731361489ae264d0f8 18,decompress 0x200004cefbc66d5d332119978a4caa526528232546190a30c72186131f3061c18292cc09d6603bf2ff8f17eab8befd85f2ef 19,decompress 0xcfa5267bde338ae99a08ccc45265a8232746191a30c7a18612b6307ed182474c0e92601a52ff4097efa0beb145f288 18,decompress 0x200004fca527e3de3eeae9f608cfac527d2823e7461f2a30f8a1877b713bac09dcc10eda9276ab73b3f01d8c5ceb90075bc4 19,decompress 0xf3a5279bde3caae9e408cf1d0478a8c3c3149e0a30efa1877be13ba3f1dce40ed9de768993b35a9d89a8eb81075a2f 18,decompress 0x2b34a558fbcabd5d55a11aab8a554d04a9e8c54b462a34311fe948f98947a7023cad11db1e8eb7b473392381311bc2c80001 19,decompress 0x15a252acbde560aeaae08d56452aaa82551462a6a31522188ff5547c1823d9811e6368ecb0475e72391d11c61a8ddbf 18,decompress 0x10000242929213ef1085748384641a2920b41104a3081d184090c203c19004ac7fbd03f97e 14,decompress 0x1508b8a7fe953a6929b2e54cb46a5f1752a10a936c548fa8516cd288f6943398a14b85057f2815793fa249f5b24f54a 18,decompress 0x1510b8a83e953c6929c2e54d346a631752c10a946c5497a85179b28905143f6ca16905070b2818993fb989f0a44f4f8 18,decompress 0xcefd266cd23325c99768cca8b865317324109906c4c77a86371f3181c18b92cc51d6627bf3118f187ab8c37d8616ef 18,decompress 0xcf8b867be93386919a2e4cc34665b17326109916c4c7fa8636b6319ed18b474c5692625a531140987fa0c331461688 18,decompress 0xfc8b87e3e93ee691f62e4fab467d3173e6109f26c4f8fa87c3713dec09eec10f6a927b2b73d7f01eac5cf49007a3c4 18,decompress 0xf87c27bc7e3ddc81ed3bcf61327aeb53d5351e9020f445e79c5c3cdf49e5348f217278f173c4109e168cf036277fd4 18,decompress 0x1598b8ac7e955e692ad2e555b46aa71754e10aa56c551fa89234a48ec4a4638122d689118f487bda429c92089890216 18,decompress 0x15a0b8acbe9560692ae2e556346aab1755010aa66c5527a89235548e1824698122e36910b0487e72421d120e1a901bf 18,decompress 0x4285c213f490834883972419a320b8b90408481b6240bd415bc18ac4ac55bd02a97e 13,decompress 0x2c4de1615c6b03b457daa2bcb855d556ae1dd56e482b56890000253acd29af694c398a5cb85297f29344948b64a3d5e5194a 19,decompress 0x163120b177858771ac1ed15fea8af6e157755ab97755b34453b9b29b0514cf6ca5e9052b0b29373148148a3e26518f8 18,decompress 0x2d72416aef0b4ee35a3da2cfd5166dc2b2eab592eeac7689000026a31f34e1c1a692cd29d6693bf3478f1a2ab8d0fd8682ef 19,decompress 0x16c120b5b785a971ad2ed1686a8b3ae159955aca775643446a2b634fed1a6474d2e92691a5347409a2fa0d0b1468288 18,decompress 0x2e924173ef0b96e35c7da2e1d516fdc2b76ab5b6eead968904ee28218140f8220652502d6e813e04078ba0220100f8880001 19,decompress 0x175120ba3785cd71ae4ed1716a8b82e15bd55adc7756d344827e14103f207e41031de814994095aa039a9010108062f 18,decompress 0x2fb2417cef0bdee35ebda2f3d5178dc2bbeab5daeeaeb68928e949418949e7024ead126b1e9337b4973924a13124c2c80001 19,decompress 0x17e120beb785f171af6ed17a6a8bcae15e155aee77576344947554a01824f98127636934b0499e724b1d12561a925bf 18,decompress 0x10000245c9022dbc115b8c8a76844f5422570911aac883ba43da221dc190d4ac863d042d7e 14,decompress 0x1624b0b0845581372be5615e3f2aea86571ea2b7e495a9a055ecd2acf6955398aa4b854d7f2a557951a24a85b253d4a 18,decompress 0x163724b165858622ac19b95fab0af5f9577432b9f515b1a055f9b2ad05155f6caa69054f0b2a589951b98a80a453cf8 18,decompress 0x16bf24b56585a622ad19b967ab0b35f9597432c9f51639a06c71f3601c1af92cd71d66b7bf3598f1abab8d57d86a6ef 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows840 : List ℕ := [decompress 0x16c724b5a585a822ad29b9682b0b39f9599432caf51641a06c6b6361ed1af474d76926b5a5359409abfa0d53146a688 18,decompress 0x174f24b9e585ca22ae39b970ab0b7df95bb432dbf516c9a084b71422c0a10c1107a9283ab741bf020cc5d0590082bc4 18,decompress 0x175724ba2585cc22ae49b9712b0b81f95bd432dcf516d1a084be14223f210e41079de8389941b5aa0c9a90581082a2f 18,decompress 0x17df24be6585ee22af59b979ab0bc5f95df432edf51759a096b4a4b2c4a583812bd689598f4abbda549c92989894a16 18,decompress 0x17e724bea585f022af69b97a2b0bc9f95e1432eef51761a096b554b2182589812be36958b04abe72541d129e1a949bf 18,decompress 0x45f9222d2c1151148a4dc44d58224fc911a18887a843cd0163c18b04ac57bd02b97e 13,decompress 0x30da4d85d02c240360ee5305b7981c54c076d5fdae2fd73d00002582cd2bef695e398aecb85717f2b74495ab64acd5e5614a 19,decompress 0x187526c328161401b08729835bcc122a605b6b00d717fb9e5839b2bf0515ef6caee905730b2b77315a148ace26560f8 18,decompress 0x31fa4d8ed02c6c03632e5317b798ac54c4f6d621ae30f73d000026eb1f3721c1b892cdb9d66dbbf36b8f1b4ab8d9fd86caef 19,decompress 0x190526c7a8163801b1a7298c5bcc5a2a629b6b12d7188b9e6eab6373ed1b8474dbe926d9a536b409b4fa0d9b146ca88 18,decompress 0x331a4d97d02cb403656e5329b7993c54c976d647ae32173d0dee286981433822185250bd6e85be042b8ba1420109f8880001 19,decompress 0x199526cc28165c01b2c729955bcca22a64db6b24d719139e86fe14343f219e410c1de85c9942d5aa159a90a01084e2f 18,decompress 0x343a4da0d02cfc0367ae533bb799cc54cdf6d66bae33373d31e94989894c270260ad12fb1e97b7b4bb3925c1312dc2c80001 19,decompress 0x1a2526d0a8168001b3e7299e5bccea2a671b6b36d719a39e98f554c4182619813063697cb04bde725d1d12e61a96dbf 18,decompress 0x100002492932474092200c90b94482de23f1511edb48eeb8471cf237c191a4ac8cbd04617e 14,decompress 0x186d4ec2d626136e307f3982ceec0e1f602ceafe6b97e8205a6cd2d0f6967398b34b85957f2c957963a24b15b25854a 18,decompress 0x18754ec31626156e308f39834eec121f604ceb006b97f8205a79b2d105167f6cb36905970b2c989963b98b10a4584f8 18,decompress 0x18fd4ec75626376e319f398bceec561f626ceb106b98782070f1f3841c1c192ce01d66ffbf37d8f1bdab8de7d86eeef 18,decompress 0x19054ec79626396e31af398c4eec5a1f628ceb126b98882070eb6385ed1c1474e06926fda537d409bdfa0de3146ee88 18,decompress 0x198d4ecbd6265b6e32bf3994ceec9e1f64aceb236b99082089371446c0a22c1110a92882b743ff021ec5d0e900873c4 18,decompress 0x19954ecc16265d6e32cf39954eeca21f64cceb246b991020893e14463f222e41109de8809943f5aa1e9a90e8108722f 18,decompress 0x1a1d4ed056267f6e33df399dceece61f66eceb356b9998209b34a4d6c4a6a38134d689a18f4cfbda669c93289899216 18,decompress 0x1a254ed09626816e33ef399e4eecea1f670ceb366b99a0209b3554d61826a98134e369a0b04cfe72661d132e1a991bf 18,decompress 0x492a7246b1122b7090f9c4827723f0f91e6748eb5c4701016bc18b44ac59bd02c97e 13,decompress 0x355931a9b26d45ed69f4bb4d365a584cd26ec68f76345841000025cacd2e2f6970398b7cb85b97f2db4496cb64b5d5e5a94a 19,decompress 0x1ab498d51936a4f6b50a5da71b2d302669576348bb1a34205cb9b2e305170f6cb7e905bb0b2db7316c148b5e265a8f8 18,decompress 0x367931b2b26d8ded6c34bb5f365ae84cd6eec6b376357841000027331f3961c1ca92ce49d6723bf38f8f1c6ab8e2fd8712ef 19,decompress 0x1b4498d99936c8f6b62a5db01b2d78266b97635abb1ac420732b6397ed1ca474e4e92721a538f409c6fa0e2b1471288 18,decompress 0x379931bbb26dd5ed6e74bb71365b784cdb6ec6d77636984116ee28b1814578222a52514d6e8a3e044f8ba2620112f8880001 19,decompress 0x1bd498de1936ecf6b74a5db91b2dc0266dd7636cbb1b54208b7e14583f22be41151de8a4994515aa279a9130108962f 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows870 : List ℕ := [decompress 0x27e9313eb269f1ed4f74ba7a3653c84c9e2ec4ef762768413ae949d1894e670272ad138b1e9c37b4df3926e13136c2c80001 19,decompress 0x148498a3d9351cf6a8da5d461b2a2c2651576289bb1444209d7554e818273981396369c4b04e1e726f1d13761a9b5bf 18,decompress 0x1000024c64c260c992f7b49752e4b4d92581312bbb0955d84a610251c19274ac933d04957e 14,decompress 0x1aa898d4d726a3a134fe7da6988d2f3c69323347bd5a2e5c5eecd2f4f6979398bc4b85dd7f2ed57975a24ba5b25cd4a 18,decompress 0x1ab098d51726a5a1350e7da7188d333c69523348bd5a365c5ef9b2f505179f6cbc6905df0b2ed89975b98ba0a45ccf8 18,decompress 0x1b3898d95726c7a1361e7daf988d773c6b723359bd5abe5c7571f3a9259d30e0e91d6747bf3a18f1cfab8e77d8736ef 18,decompress 0x1b4098d99726c9a1362e7db0188d7b3c6b92335abd5ac65c756b63a88e9d3f68e9692745a53a1409cffa0e731473688 18,decompress 0x1bc898ddd726eba1373e7db8988dbf3c6db2336bbd5b4e5c8db7146ac0a34c1119a928cab7463f0230c5d179008bbc4 18,decompress 0x1bd098de1726eda1374e7db9188dc33c6dd2336cbd5b565c8dbe146a3f234e41199de8c8994635aa309a9178108ba2f 18,decompress 0x143e94a198950a70284ad141b1ea0b7b503392801313fc2c9f84c4fab927cd093df3e9e8c44f39e2789193bdea9db2e 18,decompress 0x148098a3d7251da128de7d46188a2f3c51523289bd54465ca1f5550c1828598142636a0cb0505e72811d14061a9fdbf 18,decompress 0x4c44c260b912fd089773e4b4c42599e12b918955ea4a72e173c18b84ac5bbd02d97e 13,decompress 0x100002359ad1abab8d4c6069fd234acd1a2f68d039867cb83397f19b578cca2465db23294a 14,decompress 0x34b9b1a3050d0f6c67e9033b0b19b898ccb98658a4328f817ad68bcd5c5de302ebe9 13,decompress 0x10000238dad1c5ab8e1c60707d237f1f1bc1c0dd92c6e1d636fbf1b58f0d9ab86c7d835eef 14,decompress 0x37eb61bded0dd4746e69236da51b5408d9fa06c31435e88182d68c0d5c5fe302fbe9 13,decompress 0x1000023c1ad1dfab8eec6076fd23b3711d6c08eac1074a923a2b71cff00e6c5c72900393c4 14,decompress 0x3b3e11d63f0eae40749de3a0991cf5a8e69a8728103922f18ad68c4d5c61e3030be9 13,decompress 0x1000023f5ad1f9ab8fbc607d7d23e74a1f0c48f73807b5683d58f1e9bd8f39c8790983c616 14,decompress 0x3e7551f0180f79807b6363d4b01e9e70f31d07961a3c5bf192d68c8d5c63e3031be9 13,decompress 0x80001152d68a8d5c53e3029be914bc18a44ac51bd02897e 9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def results : Array ℕ := eval% ((candidate 891 (rows0 ++ rows30 ++ rows60 ++ rows90 ++ rows120 ++ rows150 ++ rows180 ++ rows210 ++ rows240 ++ rows270 ++ rows300 ++ rows330 ++ rows360 ++ rows390 ++ rows420 ++ rows450 ++ rows480 ++ rows510 ++ rows540 ++ rows570 ++ rows600 ++ rows630 ++ rows660 ++ rows690 ++ rows720 ++ rows750 ++ rows780 ++ rows810 ++ rows840 ++ rows870)).map (repack 891))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0 (i : ℕ) : ℕ := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (eval% (results[149]?.getD 0)) else (eval% (results[0]?.getD 0))) else (if i < 3 then (eval% (results[306]?.getD 0)) else (eval% (results[307]?.getD 0)))) else (if i < 6 then (if i < 5 then (eval% (results[506]?.getD 0)) else (eval% (results[507]?.getD 0))) else (if i < 7 then (eval% (results[509]?.getD 0)) else (eval% (results[510]?.getD 0))))) else (if i < 12 then (if i < 10 then (if i < 9 then (eval% (results[508]?.getD 0)) else (eval% (results[511]?.getD 0))) else (if i < 11 then (eval% (results[512]?.getD 0)) else (eval% (results[84]?.getD 0)))) else (if i < 14 then (if i < 13 then (eval% (results[94]?.getD 0)) else (eval% (results[104]?.getD 0))) else (if i < 15 then (eval% (results[114]?.getD 0)) else (eval% (results[124]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16 (i : ℕ) : ℕ := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (eval% (results[134]?.getD 0)) else (eval% (results[147]?.getD 0))) else (if i < 19 then (eval% (results[159]?.getD 0)) else 0)) else (if i < 22 then (if i < 21 then (eval% (results[1]?.getD 0)) else (eval% (results[2]?.getD 0))) else (if i < 23 then (eval% (results[3]?.getD 0)) else (eval% (results[4]?.getD 0))))) else (if i < 28 then (if i < 26 then (if i < 25 then (eval% (results[5]?.getD 0)) else (eval% (results[6]?.getD 0))) else (if i < 27 then (eval% (results[7]?.getD 0)) else (eval% (results[8]?.getD 0)))) else (if i < 30 then (if i < 29 then (eval% (results[9]?.getD 0)) else (eval% (results[10]?.getD 0))) else (if i < 31 then (eval% (results[11]?.getD 0)) else (eval% (results[12]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block32 (i : ℕ) : ℕ := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then (eval% (results[13]?.getD 0)) else (eval% (results[14]?.getD 0))) else (if i < 35 then (eval% (results[15]?.getD 0)) else (eval% (results[16]?.getD 0)))) else (if i < 38 then (if i < 37 then (eval% (results[17]?.getD 0)) else (eval% (results[18]?.getD 0))) else (if i < 39 then (eval% (results[19]?.getD 0)) else (eval% (results[20]?.getD 0))))) else (if i < 44 then (if i < 42 then (if i < 41 then (eval% (results[21]?.getD 0)) else (eval% (results[22]?.getD 0))) else (if i < 43 then (eval% (results[23]?.getD 0)) else (eval% (results[24]?.getD 0)))) else (if i < 46 then (if i < 45 then (eval% (results[25]?.getD 0)) else (eval% (results[26]?.getD 0))) else (if i < 47 then (eval% (results[27]?.getD 0)) else (eval% (results[28]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block48 (i : ℕ) : ℕ := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then (eval% (results[29]?.getD 0)) else (eval% (results[30]?.getD 0))) else (if i < 51 then (eval% (results[31]?.getD 0)) else (eval% (results[32]?.getD 0)))) else (if i < 54 then (if i < 53 then (eval% (results[33]?.getD 0)) else (eval% (results[34]?.getD 0))) else (if i < 55 then (eval% (results[35]?.getD 0)) else (eval% (results[36]?.getD 0))))) else (if i < 60 then (if i < 58 then (if i < 57 then (eval% (results[37]?.getD 0)) else (eval% (results[38]?.getD 0))) else (if i < 59 then (eval% (results[39]?.getD 0)) else (eval% (results[40]?.getD 0)))) else (if i < 62 then (if i < 61 then (eval% (results[41]?.getD 0)) else (eval% (results[42]?.getD 0))) else (if i < 63 then (eval% (results[43]?.getD 0)) else (eval% (results[44]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block64 (i : ℕ) : ℕ := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then (eval% (results[45]?.getD 0)) else (eval% (results[46]?.getD 0))) else (if i < 67 then (eval% (results[47]?.getD 0)) else (eval% (results[48]?.getD 0)))) else (if i < 70 then (if i < 69 then (eval% (results[49]?.getD 0)) else (eval% (results[50]?.getD 0))) else (if i < 71 then (eval% (results[51]?.getD 0)) else (eval% (results[52]?.getD 0))))) else (if i < 76 then (if i < 74 then (if i < 73 then (eval% (results[53]?.getD 0)) else (eval% (results[54]?.getD 0))) else (if i < 75 then (eval% (results[55]?.getD 0)) else (eval% (results[56]?.getD 0)))) else (if i < 78 then (if i < 77 then (eval% (results[57]?.getD 0)) else (eval% (results[58]?.getD 0))) else (if i < 79 then (eval% (results[59]?.getD 0)) else (eval% (results[60]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block80 (i : ℕ) : ℕ := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then (eval% (results[61]?.getD 0)) else (eval% (results[62]?.getD 0))) else (if i < 83 then (eval% (results[63]?.getD 0)) else (eval% (results[64]?.getD 0)))) else (if i < 86 then (if i < 85 then (eval% (results[65]?.getD 0)) else (eval% (results[66]?.getD 0))) else (if i < 87 then (eval% (results[67]?.getD 0)) else (eval% (results[68]?.getD 0))))) else (if i < 92 then (if i < 90 then (if i < 89 then (eval% (results[69]?.getD 0)) else (eval% (results[70]?.getD 0))) else (if i < 91 then (eval% (results[71]?.getD 0)) else (eval% (results[72]?.getD 0)))) else (if i < 94 then (if i < 93 then (eval% (results[308]?.getD 0)) else (eval% (results[317]?.getD 0))) else (if i < 95 then (eval% (results[326]?.getD 0)) else (eval% (results[335]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block96 (i : ℕ) : ℕ := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then (eval% (results[344]?.getD 0)) else (eval% (results[353]?.getD 0))) else (if i < 99 then (eval% (results[362]?.getD 0)) else (eval% (results[371]?.getD 0)))) else (if i < 102 then (if i < 101 then (eval% (results[202]?.getD 0)) else (eval% (results[310]?.getD 0))) else (if i < 103 then (eval% (results[318]?.getD 0)) else (eval% (results[328]?.getD 0))))) else (if i < 108 then (if i < 106 then (if i < 105 then (eval% (results[336]?.getD 0)) else (eval% (results[346]?.getD 0))) else (if i < 107 then (eval% (results[354]?.getD 0)) else (eval% (results[364]?.getD 0)))) else (if i < 110 then (if i < 109 then (eval% (results[372]?.getD 0)) else (eval% (results[203]?.getD 0))) else (if i < 111 then (eval% (results[311]?.getD 0)) else (eval% (results[319]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block112 (i : ℕ) : ℕ := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then (eval% (results[329]?.getD 0)) else (eval% (results[337]?.getD 0))) else (if i < 115 then (eval% (results[347]?.getD 0)) else (eval% (results[355]?.getD 0)))) else (if i < 118 then (if i < 117 then (eval% (results[365]?.getD 0)) else (eval% (results[373]?.getD 0))) else (if i < 119 then (eval% (results[204]?.getD 0)) else (eval% (results[309]?.getD 0))))) else (if i < 124 then (if i < 122 then (if i < 121 then (eval% (results[320]?.getD 0)) else (eval% (results[327]?.getD 0))) else (if i < 123 then (eval% (results[338]?.getD 0)) else (eval% (results[345]?.getD 0)))) else (if i < 126 then (if i < 125 then (eval% (results[356]?.getD 0)) else (eval% (results[363]?.getD 0))) else (if i < 127 then (eval% (results[374]?.getD 0)) else (eval% (results[205]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block128 (i : ℕ) : ℕ := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then (eval% (results[312]?.getD 0)) else (eval% (results[321]?.getD 0))) else (if i < 131 then (eval% (results[330]?.getD 0)) else (eval% (results[339]?.getD 0)))) else (if i < 134 then (if i < 133 then (eval% (results[348]?.getD 0)) else (eval% (results[357]?.getD 0))) else (if i < 135 then (eval% (results[366]?.getD 0)) else (eval% (results[375]?.getD 0))))) else (if i < 140 then (if i < 138 then (if i < 137 then (eval% (results[206]?.getD 0)) else (eval% (results[313]?.getD 0))) else (if i < 139 then (eval% (results[322]?.getD 0)) else (eval% (results[331]?.getD 0)))) else (if i < 142 then (if i < 141 then (eval% (results[340]?.getD 0)) else (eval% (results[349]?.getD 0))) else (if i < 143 then (eval% (results[358]?.getD 0)) else (eval% (results[367]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block144 (i : ℕ) : ℕ := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then (eval% (results[376]?.getD 0)) else (eval% (results[207]?.getD 0))) else (if i < 147 then (eval% (results[314]?.getD 0)) else (eval% (results[323]?.getD 0)))) else (if i < 150 then (if i < 149 then (eval% (results[332]?.getD 0)) else (eval% (results[341]?.getD 0))) else (if i < 151 then (eval% (results[350]?.getD 0)) else (eval% (results[359]?.getD 0))))) else (if i < 156 then (if i < 154 then (if i < 153 then (eval% (results[368]?.getD 0)) else (eval% (results[377]?.getD 0))) else (if i < 155 then (eval% (results[208]?.getD 0)) else (eval% (results[315]?.getD 0)))) else (if i < 158 then (if i < 157 then (eval% (results[324]?.getD 0)) else (eval% (results[333]?.getD 0))) else (if i < 159 then (eval% (results[342]?.getD 0)) else (eval% (results[351]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block160 (i : ℕ) : ℕ := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then (eval% (results[360]?.getD 0)) else (eval% (results[369]?.getD 0))) else (if i < 163 then (eval% (results[378]?.getD 0)) else (eval% (results[209]?.getD 0)))) else (if i < 166 then (if i < 165 then (eval% (results[316]?.getD 0)) else (eval% (results[325]?.getD 0))) else (if i < 167 then (eval% (results[334]?.getD 0)) else (eval% (results[343]?.getD 0))))) else (if i < 172 then (if i < 170 then (if i < 169 then (eval% (results[352]?.getD 0)) else (eval% (results[361]?.getD 0))) else (if i < 171 then (eval% (results[370]?.getD 0)) else (eval% (results[379]?.getD 0)))) else (if i < 174 then (if i < 173 then (eval% (results[210]?.getD 0)) else (eval% (results[380]?.getD 0))) else (if i < 175 then (eval% (results[389]?.getD 0)) else (eval% (results[416]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block176 (i : ℕ) : ℕ := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then (eval% (results[425]?.getD 0)) else (eval% (results[434]?.getD 0))) else (if i < 179 then (eval% (results[443]?.getD 0)) else (eval% (results[452]?.getD 0)))) else (if i < 182 then (if i < 181 then (eval% (results[461]?.getD 0)) else (eval% (results[215]?.getD 0))) else (if i < 183 then (eval% (results[381]?.getD 0)) else (eval% (results[390]?.getD 0))))) else (if i < 188 then (if i < 186 then (if i < 185 then (eval% (results[417]?.getD 0)) else (eval% (results[426]?.getD 0))) else (if i < 187 then (eval% (results[435]?.getD 0)) else (eval% (results[444]?.getD 0)))) else (if i < 190 then (if i < 189 then (eval% (results[453]?.getD 0)) else (eval% (results[462]?.getD 0))) else (if i < 191 then (eval% (results[216]?.getD 0)) else (eval% (results[382]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block192 (i : ℕ) : ℕ := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then (eval% (results[391]?.getD 0)) else (eval% (results[418]?.getD 0))) else (if i < 195 then (eval% (results[427]?.getD 0)) else (eval% (results[436]?.getD 0)))) else (if i < 198 then (if i < 197 then (eval% (results[445]?.getD 0)) else (eval% (results[454]?.getD 0))) else (if i < 199 then (eval% (results[463]?.getD 0)) else (eval% (results[217]?.getD 0))))) else (if i < 204 then (if i < 202 then (if i < 201 then (eval% (results[383]?.getD 0)) else (eval% (results[392]?.getD 0))) else (if i < 203 then (eval% (results[419]?.getD 0)) else (eval% (results[428]?.getD 0)))) else (if i < 206 then (if i < 205 then (eval% (results[437]?.getD 0)) else (eval% (results[446]?.getD 0))) else (if i < 207 then (eval% (results[455]?.getD 0)) else (eval% (results[464]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block208 (i : ℕ) : ℕ := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then (eval% (results[218]?.getD 0)) else (eval% (results[384]?.getD 0))) else (if i < 211 then (eval% (results[393]?.getD 0)) else (eval% (results[420]?.getD 0)))) else (if i < 214 then (if i < 213 then (eval% (results[429]?.getD 0)) else (eval% (results[438]?.getD 0))) else (if i < 215 then (eval% (results[447]?.getD 0)) else (eval% (results[456]?.getD 0))))) else (if i < 220 then (if i < 218 then (if i < 217 then (eval% (results[465]?.getD 0)) else (eval% (results[219]?.getD 0))) else (if i < 219 then (eval% (results[385]?.getD 0)) else (eval% (results[394]?.getD 0)))) else (if i < 222 then (if i < 221 then (eval% (results[421]?.getD 0)) else (eval% (results[430]?.getD 0))) else (if i < 223 then (eval% (results[439]?.getD 0)) else (eval% (results[448]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block224 (i : ℕ) : ℕ := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then (eval% (results[457]?.getD 0)) else (eval% (results[466]?.getD 0))) else (if i < 227 then (eval% (results[220]?.getD 0)) else (eval% (results[386]?.getD 0)))) else (if i < 230 then (if i < 229 then (eval% (results[395]?.getD 0)) else (eval% (results[422]?.getD 0))) else (if i < 231 then (eval% (results[431]?.getD 0)) else (eval% (results[440]?.getD 0))))) else (if i < 236 then (if i < 234 then (if i < 233 then (eval% (results[449]?.getD 0)) else (eval% (results[458]?.getD 0))) else (if i < 235 then (eval% (results[468]?.getD 0)) else (eval% (results[221]?.getD 0)))) else (if i < 238 then (if i < 237 then (eval% (results[387]?.getD 0)) else (eval% (results[396]?.getD 0))) else (if i < 239 then (eval% (results[423]?.getD 0)) else (eval% (results[432]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block240 (i : ℕ) : ℕ := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then (eval% (results[441]?.getD 0)) else (eval% (results[450]?.getD 0))) else (if i < 243 then (eval% (results[459]?.getD 0)) else (eval% (results[467]?.getD 0)))) else (if i < 246 then (if i < 245 then (eval% (results[222]?.getD 0)) else (eval% (results[388]?.getD 0))) else (if i < 247 then (eval% (results[397]?.getD 0)) else (eval% (results[424]?.getD 0))))) else (if i < 252 then (if i < 250 then (if i < 249 then (eval% (results[433]?.getD 0)) else (eval% (results[442]?.getD 0))) else (if i < 251 then (eval% (results[451]?.getD 0)) else (eval% (results[460]?.getD 0)))) else (if i < 254 then (if i < 253 then (eval% (results[469]?.getD 0)) else (eval% (results[223]?.getD 0))) else (if i < 255 then (eval% (results[470]?.getD 0)) else (eval% (results[488]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block256 (i : ℕ) : ℕ := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then (eval% (results[513]?.getD 0)) else (eval% (results[522]?.getD 0))) else (if i < 259 then (eval% (results[531]?.getD 0)) else (eval% (results[540]?.getD 0)))) else (if i < 262 then (if i < 261 then (eval% (results[549]?.getD 0)) else (eval% (results[558]?.getD 0))) else (if i < 263 then (eval% (results[228]?.getD 0)) else (eval% (results[471]?.getD 0))))) else (if i < 268 then (if i < 266 then (if i < 265 then (eval% (results[489]?.getD 0)) else (eval% (results[514]?.getD 0))) else (if i < 267 then (eval% (results[523]?.getD 0)) else (eval% (results[532]?.getD 0)))) else (if i < 270 then (if i < 269 then (eval% (results[541]?.getD 0)) else (eval% (results[550]?.getD 0))) else (if i < 271 then (eval% (results[559]?.getD 0)) else (eval% (results[229]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block272 (i : ℕ) : ℕ := (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then (eval% (results[472]?.getD 0)) else (eval% (results[490]?.getD 0))) else (if i < 275 then (eval% (results[515]?.getD 0)) else (eval% (results[524]?.getD 0)))) else (if i < 278 then (if i < 277 then (eval% (results[533]?.getD 0)) else (eval% (results[542]?.getD 0))) else (if i < 279 then (eval% (results[551]?.getD 0)) else (eval% (results[560]?.getD 0))))) else (if i < 284 then (if i < 282 then (if i < 281 then (eval% (results[230]?.getD 0)) else (eval% (results[473]?.getD 0))) else (if i < 283 then (eval% (results[491]?.getD 0)) else (eval% (results[516]?.getD 0)))) else (if i < 286 then (if i < 285 then (eval% (results[525]?.getD 0)) else (eval% (results[534]?.getD 0))) else (if i < 287 then (eval% (results[543]?.getD 0)) else (eval% (results[552]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block288 (i : ℕ) : ℕ := (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then (eval% (results[561]?.getD 0)) else (eval% (results[231]?.getD 0))) else (if i < 291 then (eval% (results[474]?.getD 0)) else (eval% (results[492]?.getD 0)))) else (if i < 294 then (if i < 293 then (eval% (results[517]?.getD 0)) else (eval% (results[526]?.getD 0))) else (if i < 295 then (eval% (results[535]?.getD 0)) else (eval% (results[544]?.getD 0))))) else (if i < 300 then (if i < 298 then (if i < 297 then (eval% (results[553]?.getD 0)) else (eval% (results[562]?.getD 0))) else (if i < 299 then (eval% (results[232]?.getD 0)) else (eval% (results[475]?.getD 0)))) else (if i < 302 then (if i < 301 then (eval% (results[493]?.getD 0)) else (eval% (results[518]?.getD 0))) else (if i < 303 then (eval% (results[527]?.getD 0)) else (eval% (results[536]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block304 (i : ℕ) : ℕ := (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then (eval% (results[545]?.getD 0)) else (eval% (results[554]?.getD 0))) else (if i < 307 then (eval% (results[563]?.getD 0)) else (eval% (results[233]?.getD 0)))) else (if i < 310 then (if i < 309 then (eval% (results[476]?.getD 0)) else (eval% (results[494]?.getD 0))) else (if i < 311 then (eval% (results[519]?.getD 0)) else (eval% (results[528]?.getD 0))))) else (if i < 316 then (if i < 314 then (if i < 313 then (eval% (results[537]?.getD 0)) else (eval% (results[546]?.getD 0))) else (if i < 315 then (eval% (results[555]?.getD 0)) else (eval% (results[564]?.getD 0)))) else (if i < 318 then (if i < 317 then (eval% (results[234]?.getD 0)) else (eval% (results[477]?.getD 0))) else (if i < 319 then (eval% (results[495]?.getD 0)) else (eval% (results[520]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block320 (i : ℕ) : ℕ := (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then (eval% (results[529]?.getD 0)) else (eval% (results[538]?.getD 0))) else (if i < 323 then (eval% (results[547]?.getD 0)) else (eval% (results[556]?.getD 0)))) else (if i < 326 then (if i < 325 then (eval% (results[565]?.getD 0)) else (eval% (results[235]?.getD 0))) else (if i < 327 then (eval% (results[478]?.getD 0)) else (eval% (results[496]?.getD 0))))) else (if i < 332 then (if i < 330 then (if i < 329 then (eval% (results[521]?.getD 0)) else (eval% (results[530]?.getD 0))) else (if i < 331 then (eval% (results[539]?.getD 0)) else (eval% (results[548]?.getD 0)))) else (if i < 334 then (if i < 333 then (eval% (results[557]?.getD 0)) else (eval% (results[566]?.getD 0))) else (if i < 335 then (eval% (results[236]?.getD 0)) else (eval% (results[567]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block336 (i : ℕ) : ℕ := (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then (eval% (results[576]?.getD 0)) else (eval% (results[585]?.getD 0))) else (if i < 339 then (eval% (results[594]?.getD 0)) else (eval% (results[603]?.getD 0)))) else (if i < 342 then (if i < 341 then (eval% (results[612]?.getD 0)) else (eval% (results[621]?.getD 0))) else (if i < 343 then (eval% (results[639]?.getD 0)) else (eval% (results[241]?.getD 0))))) else (if i < 348 then (if i < 346 then (if i < 345 then (eval% (results[568]?.getD 0)) else (eval% (results[577]?.getD 0))) else (if i < 347 then (eval% (results[586]?.getD 0)) else (eval% (results[595]?.getD 0)))) else (if i < 350 then (if i < 349 then (eval% (results[604]?.getD 0)) else (eval% (results[613]?.getD 0))) else (if i < 351 then (eval% (results[622]?.getD 0)) else (eval% (results[640]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block352 (i : ℕ) : ℕ := (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then (eval% (results[242]?.getD 0)) else (eval% (results[569]?.getD 0))) else (if i < 355 then (eval% (results[578]?.getD 0)) else (eval% (results[587]?.getD 0)))) else (if i < 358 then (if i < 357 then (eval% (results[596]?.getD 0)) else (eval% (results[605]?.getD 0))) else (if i < 359 then (eval% (results[614]?.getD 0)) else (eval% (results[623]?.getD 0))))) else (if i < 364 then (if i < 362 then (if i < 361 then (eval% (results[641]?.getD 0)) else (eval% (results[243]?.getD 0))) else (if i < 363 then (eval% (results[570]?.getD 0)) else (eval% (results[579]?.getD 0)))) else (if i < 366 then (if i < 365 then (eval% (results[588]?.getD 0)) else (eval% (results[597]?.getD 0))) else (if i < 367 then (eval% (results[606]?.getD 0)) else (eval% (results[615]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block368 (i : ℕ) : ℕ := (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then (eval% (results[624]?.getD 0)) else (eval% (results[642]?.getD 0))) else (if i < 371 then (eval% (results[244]?.getD 0)) else (eval% (results[571]?.getD 0)))) else (if i < 374 then (if i < 373 then (eval% (results[580]?.getD 0)) else (eval% (results[589]?.getD 0))) else (if i < 375 then (eval% (results[598]?.getD 0)) else (eval% (results[607]?.getD 0))))) else (if i < 380 then (if i < 378 then (if i < 377 then (eval% (results[616]?.getD 0)) else (eval% (results[625]?.getD 0))) else (if i < 379 then (eval% (results[643]?.getD 0)) else (eval% (results[245]?.getD 0)))) else (if i < 382 then (if i < 381 then (eval% (results[572]?.getD 0)) else (eval% (results[581]?.getD 0))) else (if i < 383 then (eval% (results[590]?.getD 0)) else (eval% (results[599]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block384 (i : ℕ) : ℕ := (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then (eval% (results[608]?.getD 0)) else (eval% (results[617]?.getD 0))) else (if i < 387 then (eval% (results[626]?.getD 0)) else (eval% (results[644]?.getD 0)))) else (if i < 390 then (if i < 389 then (eval% (results[246]?.getD 0)) else (eval% (results[573]?.getD 0))) else (if i < 391 then (eval% (results[582]?.getD 0)) else (eval% (results[591]?.getD 0))))) else (if i < 396 then (if i < 394 then (if i < 393 then (eval% (results[600]?.getD 0)) else (eval% (results[609]?.getD 0))) else (if i < 395 then (eval% (results[618]?.getD 0)) else (eval% (results[627]?.getD 0)))) else (if i < 398 then (if i < 397 then (eval% (results[645]?.getD 0)) else (eval% (results[247]?.getD 0))) else (if i < 399 then (eval% (results[574]?.getD 0)) else (eval% (results[583]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block400 (i : ℕ) : ℕ := (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then (eval% (results[592]?.getD 0)) else (eval% (results[601]?.getD 0))) else (if i < 403 then (eval% (results[610]?.getD 0)) else (eval% (results[619]?.getD 0)))) else (if i < 406 then (if i < 405 then (eval% (results[628]?.getD 0)) else (eval% (results[646]?.getD 0))) else (if i < 407 then (eval% (results[248]?.getD 0)) else (eval% (results[575]?.getD 0))))) else (if i < 412 then (if i < 410 then (if i < 409 then (eval% (results[584]?.getD 0)) else (eval% (results[593]?.getD 0))) else (if i < 411 then (eval% (results[602]?.getD 0)) else (eval% (results[611]?.getD 0)))) else (if i < 414 then (if i < 413 then (eval% (results[620]?.getD 0)) else (eval% (results[629]?.getD 0))) else (if i < 415 then (eval% (results[647]?.getD 0)) else (eval% (results[249]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block416 (i : ℕ) : ℕ := (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then (eval% (results[254]?.getD 0)) else (eval% (results[170]?.getD 0))) else (if i < 419 then (eval% (results[267]?.getD 0)) else (eval% (results[174]?.getD 0)))) else (if i < 422 then (if i < 421 then (eval% (results[280]?.getD 0)) else (eval% (results[178]?.getD 0))) else (if i < 423 then (eval% (results[293]?.getD 0)) else (eval% (results[182]?.getD 0))))) else (if i < 428 then (if i < 426 then (if i < 425 then (eval% (results[162]?.getD 0)) else (eval% (results[255]?.getD 0))) else (if i < 427 then (eval% (results[171]?.getD 0)) else (eval% (results[268]?.getD 0)))) else (if i < 430 then (if i < 429 then (eval% (results[175]?.getD 0)) else (eval% (results[281]?.getD 0))) else (if i < 431 then (eval% (results[179]?.getD 0)) else (eval% (results[294]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block432 (i : ℕ) : ℕ := (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then (eval% (results[183]?.getD 0)) else (eval% (results[163]?.getD 0))) else (if i < 435 then (eval% (results[256]?.getD 0)) else (eval% (results[172]?.getD 0)))) else (if i < 438 then (if i < 437 then (eval% (results[269]?.getD 0)) else (eval% (results[176]?.getD 0))) else (if i < 439 then (eval% (results[282]?.getD 0)) else (eval% (results[180]?.getD 0))))) else (if i < 444 then (if i < 442 then (if i < 441 then (eval% (results[295]?.getD 0)) else (eval% (results[184]?.getD 0))) else (if i < 443 then (eval% (results[164]?.getD 0)) else (eval% (results[257]?.getD 0)))) else (if i < 446 then (if i < 445 then (eval% (results[173]?.getD 0)) else (eval% (results[270]?.getD 0))) else (if i < 447 then (eval% (results[177]?.getD 0)) else (eval% (results[283]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block448 (i : ℕ) : ℕ := (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then (eval% (results[181]?.getD 0)) else (eval% (results[296]?.getD 0))) else (if i < 451 then (eval% (results[185]?.getD 0)) else (eval% (results[165]?.getD 0)))) else (if i < 454 then (if i < 453 then (eval% (results[138]?.getD 0)) else (eval% (results[73]?.getD 0))) else (if i < 455 then (eval% (results[141]?.getD 0)) else (eval% (results[74]?.getD 0))))) else (if i < 460 then (if i < 458 then (if i < 457 then (eval% (results[144]?.getD 0)) else (eval% (results[75]?.getD 0))) else (if i < 459 then (eval% (results[148]?.getD 0)) else (eval% (results[76]?.getD 0)))) else (if i < 462 then (if i < 461 then 0 else (eval% (results[77]?.getD 0))) else (if i < 463 then (eval% (results[78]?.getD 0)) else (eval% (results[79]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block464 (i : ℕ) : ℕ := (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then (eval% (results[80]?.getD 0)) else (eval% (results[81]?.getD 0))) else (if i < 467 then (eval% (results[82]?.getD 0)) else (eval% (results[83]?.getD 0)))) else (if i < 470 then (if i < 469 then (eval% (results[85]?.getD 0)) else (eval% (results[86]?.getD 0))) else (if i < 471 then (eval% (results[87]?.getD 0)) else (eval% (results[88]?.getD 0))))) else (if i < 476 then (if i < 474 then (if i < 473 then (eval% (results[89]?.getD 0)) else (eval% (results[90]?.getD 0))) else (if i < 475 then (eval% (results[91]?.getD 0)) else (eval% (results[92]?.getD 0)))) else (if i < 478 then (if i < 477 then (eval% (results[93]?.getD 0)) else (eval% (results[95]?.getD 0))) else (if i < 479 then (eval% (results[96]?.getD 0)) else (eval% (results[97]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block480 (i : ℕ) : ℕ := (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then (eval% (results[98]?.getD 0)) else (eval% (results[99]?.getD 0))) else (if i < 483 then (eval% (results[100]?.getD 0)) else (eval% (results[101]?.getD 0)))) else (if i < 486 then (if i < 485 then (eval% (results[102]?.getD 0)) else (eval% (results[103]?.getD 0))) else (if i < 487 then (eval% (results[105]?.getD 0)) else (eval% (results[106]?.getD 0))))) else (if i < 492 then (if i < 490 then (if i < 489 then (eval% (results[107]?.getD 0)) else (eval% (results[108]?.getD 0))) else (if i < 491 then (eval% (results[109]?.getD 0)) else (eval% (results[110]?.getD 0)))) else (if i < 494 then (if i < 493 then (eval% (results[111]?.getD 0)) else (eval% (results[112]?.getD 0))) else (if i < 495 then (eval% (results[113]?.getD 0)) else (eval% (results[115]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block496 (i : ℕ) : ℕ := (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then (eval% (results[116]?.getD 0)) else (eval% (results[117]?.getD 0))) else (if i < 499 then (eval% (results[118]?.getD 0)) else (eval% (results[119]?.getD 0)))) else (if i < 502 then (if i < 501 then (eval% (results[120]?.getD 0)) else (eval% (results[121]?.getD 0))) else (if i < 503 then (eval% (results[122]?.getD 0)) else (eval% (results[123]?.getD 0))))) else (if i < 508 then (if i < 506 then (if i < 505 then (eval% (results[125]?.getD 0)) else (eval% (results[126]?.getD 0))) else (if i < 507 then (eval% (results[127]?.getD 0)) else (eval% (results[128]?.getD 0)))) else (if i < 510 then (if i < 509 then (eval% (results[129]?.getD 0)) else (eval% (results[130]?.getD 0))) else (if i < 511 then (eval% (results[131]?.getD 0)) else (eval% (results[132]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block512 (i : ℕ) : ℕ := (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then (eval% (results[133]?.getD 0)) else (eval% (results[135]?.getD 0))) else (if i < 515 then (eval% (results[136]?.getD 0)) else (eval% (results[137]?.getD 0)))) else (if i < 518 then (if i < 517 then (eval% (results[139]?.getD 0)) else (eval% (results[140]?.getD 0))) else (if i < 519 then (eval% (results[142]?.getD 0)) else (eval% (results[143]?.getD 0))))) else (if i < 524 then (if i < 522 then (if i < 521 then (eval% (results[145]?.getD 0)) else (eval% (results[146]?.getD 0))) else (if i < 523 then (eval% (results[150]?.getD 0)) else (eval% (results[151]?.getD 0)))) else (if i < 526 then (if i < 525 then (eval% (results[152]?.getD 0)) else (eval% (results[153]?.getD 0))) else (if i < 527 then (eval% (results[154]?.getD 0)) else (eval% (results[155]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block528 (i : ℕ) : ℕ := (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then (eval% (results[156]?.getD 0)) else (eval% (results[157]?.getD 0))) else (if i < 531 then (eval% (results[158]?.getD 0)) else (eval% (results[160]?.getD 0)))) else (if i < 534 then (if i < 533 then (eval% (results[161]?.getD 0)) else (eval% (results[657]?.getD 0))) else (if i < 535 then (eval% (results[658]?.getD 0)) else (eval% (results[398]?.getD 0))))) else (if i < 540 then (if i < 538 then (if i < 537 then (eval% (results[399]?.getD 0)) else (eval% (results[497]?.getD 0))) else (if i < 539 then (eval% (results[479]?.getD 0)) else (eval% (results[675]?.getD 0)))) else (if i < 542 then (if i < 541 then (eval% (results[676]?.getD 0)) else (eval% (results[258]?.getD 0))) else (if i < 543 then (eval% (results[659]?.getD 0)) else (eval% (results[660]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block544 (i : ℕ) : ℕ := (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then (eval% (results[400]?.getD 0)) else (eval% (results[401]?.getD 0))) else (if i < 547 then (eval% (results[498]?.getD 0)) else (eval% (results[480]?.getD 0)))) else (if i < 550 then (if i < 549 then (eval% (results[677]?.getD 0)) else (eval% (results[678]?.getD 0))) else (if i < 551 then (eval% (results[259]?.getD 0)) else (eval% (results[661]?.getD 0))))) else (if i < 556 then (if i < 554 then (if i < 553 then (eval% (results[662]?.getD 0)) else (eval% (results[402]?.getD 0))) else (if i < 555 then (eval% (results[403]?.getD 0)) else (eval% (results[499]?.getD 0)))) else (if i < 558 then (if i < 557 then (eval% (results[482]?.getD 0)) else (eval% (results[679]?.getD 0))) else (if i < 559 then (eval% (results[680]?.getD 0)) else (eval% (results[260]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block560 (i : ℕ) : ℕ := (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then (eval% (results[663]?.getD 0)) else (eval% (results[664]?.getD 0))) else (if i < 563 then (eval% (results[404]?.getD 0)) else (eval% (results[406]?.getD 0)))) else (if i < 566 then (if i < 565 then (eval% (results[500]?.getD 0)) else (eval% (results[483]?.getD 0))) else (if i < 567 then (eval% (results[681]?.getD 0)) else (eval% (results[682]?.getD 0))))) else (if i < 572 then (if i < 570 then (if i < 569 then (eval% (results[261]?.getD 0)) else (eval% (results[665]?.getD 0))) else (if i < 571 then (eval% (results[666]?.getD 0)) else (eval% (results[407]?.getD 0)))) else (if i < 574 then (if i < 573 then (eval% (results[408]?.getD 0)) else (eval% (results[501]?.getD 0))) else (if i < 575 then (eval% (results[481]?.getD 0)) else (eval% (results[683]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block576 (i : ℕ) : ℕ := (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then (eval% (results[684]?.getD 0)) else (eval% (results[262]?.getD 0))) else (if i < 579 then (eval% (results[667]?.getD 0)) else (eval% (results[668]?.getD 0)))) else (if i < 582 then (if i < 581 then (eval% (results[409]?.getD 0)) else (eval% (results[410]?.getD 0))) else (if i < 583 then (eval% (results[502]?.getD 0)) else (eval% (results[484]?.getD 0))))) else (if i < 588 then (if i < 586 then (if i < 585 then (eval% (results[685]?.getD 0)) else (eval% (results[686]?.getD 0))) else (if i < 587 then (eval% (results[263]?.getD 0)) else (eval% (results[669]?.getD 0)))) else (if i < 590 then (if i < 589 then (eval% (results[670]?.getD 0)) else (eval% (results[411]?.getD 0))) else (if i < 591 then (eval% (results[412]?.getD 0)) else (eval% (results[503]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block592 (i : ℕ) : ℕ := (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then (eval% (results[485]?.getD 0)) else (eval% (results[687]?.getD 0))) else (if i < 595 then (eval% (results[688]?.getD 0)) else (eval% (results[264]?.getD 0)))) else (if i < 598 then (if i < 597 then (eval% (results[671]?.getD 0)) else (eval% (results[672]?.getD 0))) else (if i < 599 then (eval% (results[413]?.getD 0)) else (eval% (results[414]?.getD 0))))) else (if i < 604 then (if i < 602 then (if i < 601 then (eval% (results[504]?.getD 0)) else (eval% (results[486]?.getD 0))) else (if i < 603 then (eval% (results[689]?.getD 0)) else (eval% (results[690]?.getD 0)))) else (if i < 606 then (if i < 605 then (eval% (results[265]?.getD 0)) else (eval% (results[673]?.getD 0))) else (if i < 607 then (eval% (results[674]?.getD 0)) else (eval% (results[405]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block608 (i : ℕ) : ℕ := (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then (eval% (results[415]?.getD 0)) else (eval% (results[505]?.getD 0))) else (if i < 611 then (eval% (results[487]?.getD 0)) else (eval% (results[691]?.getD 0)))) else (if i < 614 then (if i < 613 then (eval% (results[692]?.getD 0)) else (eval% (results[266]?.getD 0))) else (if i < 615 then (eval% (results[693]?.getD 0)) else (eval% (results[694]?.getD 0))))) else (if i < 620 then (if i < 618 then (if i < 617 then (eval% (results[711]?.getD 0)) else (eval% (results[712]?.getD 0))) else (if i < 619 then (eval% (results[729]?.getD 0)) else (eval% (results[730]?.getD 0)))) else (if i < 622 then (if i < 621 then (eval% (results[747]?.getD 0)) else (eval% (results[748]?.getD 0))) else (if i < 623 then (eval% (results[271]?.getD 0)) else (eval% (results[696]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block624 (i : ℕ) : ℕ := (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then (eval% (results[697]?.getD 0)) else (eval% (results[713]?.getD 0))) else (if i < 627 then (eval% (results[714]?.getD 0)) else (eval% (results[731]?.getD 0)))) else (if i < 630 then (if i < 629 then (eval% (results[732]?.getD 0)) else (eval% (results[749]?.getD 0))) else (if i < 631 then (eval% (results[750]?.getD 0)) else (eval% (results[272]?.getD 0))))) else (if i < 636 then (if i < 634 then (if i < 633 then (eval% (results[698]?.getD 0)) else (eval% (results[699]?.getD 0))) else (if i < 635 then (eval% (results[715]?.getD 0)) else (eval% (results[716]?.getD 0)))) else (if i < 638 then (if i < 637 then (eval% (results[733]?.getD 0)) else (eval% (results[734]?.getD 0))) else (if i < 639 then (eval% (results[751]?.getD 0)) else (eval% (results[752]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block640 (i : ℕ) : ℕ := (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then (eval% (results[273]?.getD 0)) else (eval% (results[700]?.getD 0))) else (if i < 643 then (eval% (results[701]?.getD 0)) else (eval% (results[717]?.getD 0)))) else (if i < 646 then (if i < 645 then (eval% (results[718]?.getD 0)) else (eval% (results[735]?.getD 0))) else (if i < 647 then (eval% (results[736]?.getD 0)) else (eval% (results[753]?.getD 0))))) else (if i < 652 then (if i < 650 then (if i < 649 then (eval% (results[754]?.getD 0)) else (eval% (results[274]?.getD 0))) else (if i < 651 then (eval% (results[702]?.getD 0)) else (eval% (results[703]?.getD 0)))) else (if i < 654 then (if i < 653 then (eval% (results[719]?.getD 0)) else (eval% (results[720]?.getD 0))) else (if i < 655 then (eval% (results[737]?.getD 0)) else (eval% (results[738]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block656 (i : ℕ) : ℕ := (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then (eval% (results[755]?.getD 0)) else (eval% (results[756]?.getD 0))) else (if i < 659 then (eval% (results[275]?.getD 0)) else (eval% (results[704]?.getD 0)))) else (if i < 662 then (if i < 661 then (eval% (results[705]?.getD 0)) else (eval% (results[721]?.getD 0))) else (if i < 663 then (eval% (results[722]?.getD 0)) else (eval% (results[739]?.getD 0))))) else (if i < 668 then (if i < 666 then (if i < 665 then (eval% (results[740]?.getD 0)) else (eval% (results[757]?.getD 0))) else (if i < 667 then (eval% (results[758]?.getD 0)) else (eval% (results[276]?.getD 0)))) else (if i < 670 then (if i < 669 then (eval% (results[706]?.getD 0)) else (eval% (results[707]?.getD 0))) else (if i < 671 then (eval% (results[723]?.getD 0)) else (eval% (results[724]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block672 (i : ℕ) : ℕ := (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then (eval% (results[741]?.getD 0)) else (eval% (results[742]?.getD 0))) else (if i < 675 then (eval% (results[759]?.getD 0)) else (eval% (results[760]?.getD 0)))) else (if i < 678 then (if i < 677 then (eval% (results[277]?.getD 0)) else (eval% (results[708]?.getD 0))) else (if i < 679 then (eval% (results[709]?.getD 0)) else (eval% (results[725]?.getD 0))))) else (if i < 684 then (if i < 682 then (if i < 681 then (eval% (results[726]?.getD 0)) else (eval% (results[743]?.getD 0))) else (if i < 683 then (eval% (results[744]?.getD 0)) else (eval% (results[761]?.getD 0)))) else (if i < 686 then (if i < 685 then (eval% (results[762]?.getD 0)) else (eval% (results[278]?.getD 0))) else (if i < 687 then (eval% (results[695]?.getD 0)) else (eval% (results[710]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block688 (i : ℕ) : ℕ := (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then (eval% (results[727]?.getD 0)) else (eval% (results[728]?.getD 0))) else (if i < 691 then (eval% (results[745]?.getD 0)) else (eval% (results[746]?.getD 0)))) else (if i < 694 then (if i < 693 then (eval% (results[763]?.getD 0)) else (eval% (results[764]?.getD 0))) else (if i < 695 then (eval% (results[279]?.getD 0)) else (eval% (results[765]?.getD 0))))) else (if i < 700 then (if i < 698 then (if i < 697 then (eval% (results[767]?.getD 0)) else (eval% (results[783]?.getD 0))) else (if i < 699 then (eval% (results[785]?.getD 0)) else (eval% (results[801]?.getD 0)))) else (if i < 702 then (if i < 701 then (eval% (results[802]?.getD 0)) else (eval% (results[819]?.getD 0))) else (if i < 703 then (eval% (results[820]?.getD 0)) else (eval% (results[284]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block704 (i : ℕ) : ℕ := (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then (eval% (results[766]?.getD 0)) else (eval% (results[768]?.getD 0))) else (if i < 707 then (eval% (results[784]?.getD 0)) else (eval% (results[786]?.getD 0)))) else (if i < 710 then (if i < 709 then (eval% (results[803]?.getD 0)) else (eval% (results[804]?.getD 0))) else (if i < 711 then (eval% (results[821]?.getD 0)) else (eval% (results[822]?.getD 0))))) else (if i < 716 then (if i < 714 then (if i < 713 then (eval% (results[285]?.getD 0)) else (eval% (results[769]?.getD 0))) else (if i < 715 then (eval% (results[770]?.getD 0)) else (eval% (results[787]?.getD 0)))) else (if i < 718 then (if i < 717 then (eval% (results[788]?.getD 0)) else (eval% (results[805]?.getD 0))) else (if i < 719 then (eval% (results[806]?.getD 0)) else (eval% (results[823]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block720 (i : ℕ) : ℕ := (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then (eval% (results[824]?.getD 0)) else (eval% (results[286]?.getD 0))) else (if i < 723 then (eval% (results[771]?.getD 0)) else (eval% (results[772]?.getD 0)))) else (if i < 726 then (if i < 725 then (eval% (results[789]?.getD 0)) else (eval% (results[790]?.getD 0))) else (if i < 727 then (eval% (results[807]?.getD 0)) else (eval% (results[808]?.getD 0))))) else (if i < 732 then (if i < 730 then (if i < 729 then (eval% (results[825]?.getD 0)) else (eval% (results[826]?.getD 0))) else (if i < 731 then (eval% (results[287]?.getD 0)) else (eval% (results[773]?.getD 0)))) else (if i < 734 then (if i < 733 then (eval% (results[774]?.getD 0)) else (eval% (results[791]?.getD 0))) else (if i < 735 then (eval% (results[792]?.getD 0)) else (eval% (results[809]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block736 (i : ℕ) : ℕ := (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then (eval% (results[810]?.getD 0)) else (eval% (results[827]?.getD 0))) else (if i < 739 then (eval% (results[828]?.getD 0)) else (eval% (results[288]?.getD 0)))) else (if i < 742 then (if i < 741 then (eval% (results[775]?.getD 0)) else (eval% (results[776]?.getD 0))) else (if i < 743 then (eval% (results[793]?.getD 0)) else (eval% (results[794]?.getD 0))))) else (if i < 748 then (if i < 746 then (if i < 745 then (eval% (results[811]?.getD 0)) else (eval% (results[812]?.getD 0))) else (if i < 747 then (eval% (results[829]?.getD 0)) else (eval% (results[830]?.getD 0)))) else (if i < 750 then (if i < 749 then (eval% (results[289]?.getD 0)) else (eval% (results[777]?.getD 0))) else (if i < 751 then (eval% (results[778]?.getD 0)) else (eval% (results[795]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block752 (i : ℕ) : ℕ := (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then (eval% (results[796]?.getD 0)) else (eval% (results[813]?.getD 0))) else (if i < 755 then (eval% (results[814]?.getD 0)) else (eval% (results[831]?.getD 0)))) else (if i < 758 then (if i < 757 then (eval% (results[832]?.getD 0)) else (eval% (results[290]?.getD 0))) else (if i < 759 then (eval% (results[779]?.getD 0)) else (eval% (results[780]?.getD 0))))) else (if i < 764 then (if i < 762 then (if i < 761 then (eval% (results[797]?.getD 0)) else (eval% (results[798]?.getD 0))) else (if i < 763 then (eval% (results[815]?.getD 0)) else (eval% (results[816]?.getD 0)))) else (if i < 766 then (if i < 765 then (eval% (results[833]?.getD 0)) else (eval% (results[834]?.getD 0))) else (if i < 767 then (eval% (results[291]?.getD 0)) else (eval% (results[781]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block768 (i : ℕ) : ℕ := (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then (eval% (results[782]?.getD 0)) else (eval% (results[799]?.getD 0))) else (if i < 771 then (eval% (results[800]?.getD 0)) else (eval% (results[817]?.getD 0)))) else (if i < 774 then (if i < 773 then (eval% (results[818]?.getD 0)) else (eval% (results[835]?.getD 0))) else (if i < 775 then (eval% (results[836]?.getD 0)) else (eval% (results[292]?.getD 0))))) else (if i < 780 then (if i < 778 then (if i < 777 then (eval% (results[837]?.getD 0)) else (eval% (results[838]?.getD 0))) else (if i < 779 then (eval% (results[855]?.getD 0)) else (eval% (results[856]?.getD 0)))) else (if i < 782 then (if i < 781 then (eval% (results[873]?.getD 0)) else (eval% (results[874]?.getD 0))) else (if i < 783 then (eval% (results[630]?.getD 0)) else (eval% (results[648]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block784 (i : ℕ) : ℕ := (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then (eval% (results[297]?.getD 0)) else (eval% (results[839]?.getD 0))) else (if i < 787 then (eval% (results[840]?.getD 0)) else (eval% (results[857]?.getD 0)))) else (if i < 790 then (if i < 789 then (eval% (results[858]?.getD 0)) else (eval% (results[875]?.getD 0))) else (if i < 791 then (eval% (results[876]?.getD 0)) else (eval% (results[631]?.getD 0))))) else (if i < 796 then (if i < 794 then (if i < 793 then (eval% (results[649]?.getD 0)) else (eval% (results[298]?.getD 0))) else (if i < 795 then (eval% (results[841]?.getD 0)) else (eval% (results[842]?.getD 0)))) else (if i < 798 then (if i < 797 then (eval% (results[859]?.getD 0)) else (eval% (results[860]?.getD 0))) else (if i < 799 then (eval% (results[877]?.getD 0)) else (eval% (results[878]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block800 (i : ℕ) : ℕ := (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then (eval% (results[632]?.getD 0)) else (eval% (results[650]?.getD 0))) else (if i < 803 then (eval% (results[299]?.getD 0)) else (eval% (results[843]?.getD 0)))) else (if i < 806 then (if i < 805 then (eval% (results[844]?.getD 0)) else (eval% (results[861]?.getD 0))) else (if i < 807 then (eval% (results[862]?.getD 0)) else (eval% (results[879]?.getD 0))))) else (if i < 812 then (if i < 810 then (if i < 809 then (eval% (results[880]?.getD 0)) else (eval% (results[633]?.getD 0))) else (if i < 811 then (eval% (results[651]?.getD 0)) else (eval% (results[300]?.getD 0)))) else (if i < 814 then (if i < 813 then (eval% (results[845]?.getD 0)) else (eval% (results[846]?.getD 0))) else (if i < 815 then (eval% (results[863]?.getD 0)) else (eval% (results[864]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block816 (i : ℕ) : ℕ := (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then (eval% (results[881]?.getD 0)) else (eval% (results[882]?.getD 0))) else (if i < 819 then (eval% (results[634]?.getD 0)) else (eval% (results[652]?.getD 0)))) else (if i < 822 then (if i < 821 then (eval% (results[301]?.getD 0)) else (eval% (results[847]?.getD 0))) else (if i < 823 then (eval% (results[848]?.getD 0)) else (eval% (results[865]?.getD 0))))) else (if i < 828 then (if i < 826 then (if i < 825 then (eval% (results[866]?.getD 0)) else (eval% (results[883]?.getD 0))) else (if i < 827 then (eval% (results[884]?.getD 0)) else (eval% (results[635]?.getD 0)))) else (if i < 830 then (if i < 829 then (eval% (results[653]?.getD 0)) else (eval% (results[302]?.getD 0))) else (if i < 831 then (eval% (results[849]?.getD 0)) else (eval% (results[850]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block832 (i : ℕ) : ℕ := (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then (eval% (results[867]?.getD 0)) else (eval% (results[868]?.getD 0))) else (if i < 835 then (eval% (results[885]?.getD 0)) else (eval% (results[886]?.getD 0)))) else (if i < 838 then (if i < 837 then (eval% (results[636]?.getD 0)) else (eval% (results[654]?.getD 0))) else (if i < 839 then (eval% (results[303]?.getD 0)) else (eval% (results[851]?.getD 0))))) else (if i < 844 then (if i < 842 then (if i < 841 then (eval% (results[852]?.getD 0)) else (eval% (results[869]?.getD 0))) else (if i < 843 then (eval% (results[870]?.getD 0)) else (eval% (results[887]?.getD 0)))) else (if i < 846 then (if i < 845 then (eval% (results[888]?.getD 0)) else (eval% (results[637]?.getD 0))) else (if i < 847 then (eval% (results[655]?.getD 0)) else (eval% (results[304]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block848 (i : ℕ) : ℕ := (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then (eval% (results[853]?.getD 0)) else (eval% (results[854]?.getD 0))) else (if i < 851 then (eval% (results[871]?.getD 0)) else (eval% (results[872]?.getD 0)))) else (if i < 854 then (if i < 853 then (eval% (results[889]?.getD 0)) else (eval% (results[890]?.getD 0))) else (if i < 855 then (eval% (results[638]?.getD 0)) else (eval% (results[656]?.getD 0))))) else (if i < 860 then (if i < 858 then (if i < 857 then (eval% (results[305]?.getD 0)) else (eval% (results[211]?.getD 0))) else (if i < 859 then (eval% (results[186]?.getD 0)) else (eval% (results[224]?.getD 0)))) else (if i < 862 then (if i < 861 then (eval% (results[190]?.getD 0)) else (eval% (results[237]?.getD 0))) else (if i < 863 then (eval% (results[194]?.getD 0)) else (eval% (results[250]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block864 (i : ℕ) : ℕ := (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then (eval% (results[198]?.getD 0)) else (eval% (results[166]?.getD 0))) else (if i < 867 then (eval% (results[212]?.getD 0)) else (eval% (results[187]?.getD 0)))) else (if i < 870 then (if i < 869 then (eval% (results[225]?.getD 0)) else (eval% (results[191]?.getD 0))) else (if i < 871 then (eval% (results[238]?.getD 0)) else (eval% (results[195]?.getD 0))))) else (if i < 876 then (if i < 874 then (if i < 873 then (eval% (results[251]?.getD 0)) else (eval% (results[199]?.getD 0))) else (if i < 875 then (eval% (results[167]?.getD 0)) else (eval% (results[213]?.getD 0)))) else (if i < 878 then (if i < 877 then (eval% (results[188]?.getD 0)) else (eval% (results[226]?.getD 0))) else (if i < 879 then (eval% (results[192]?.getD 0)) else (eval% (results[239]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block880 (i : ℕ) : ℕ := (if i < 886 then (if i < 883 then (if i < 881 then (eval% (results[196]?.getD 0)) else (if i < 882 then (eval% (results[252]?.getD 0)) else (eval% (results[200]?.getD 0)))) else (if i < 884 then (eval% (results[168]?.getD 0)) else (if i < 885 then (eval% (results[214]?.getD 0)) else (eval% (results[189]?.getD 0))))) else (if i < 889 then (if i < 887 then (eval% (results[227]?.getD 0)) else (if i < 888 then (eval% (results[193]?.getD 0)) else (eval% (results[240]?.getD 0)))) else (if i < 891 then (if i < 890 then (eval% (results[197]?.getD 0)) else (eval% (results[253]?.getD 0))) else (if i < 892 then (eval% (results[201]?.getD 0)) else (eval% (results[169]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def value (i : ℕ) : ℕ := (if i < 448 then (if i < 224 then (if i < 112 then (if i < 48 then (if i < 16 then block0 i else (if i < 32 then block16 i else block32 i)) else (if i < 80 then (if i < 64 then block48 i else block64 i) else (if i < 96 then block80 i else block96 i))) else (if i < 160 then (if i < 128 then block112 i else (if i < 144 then block128 i else block144 i)) else (if i < 192 then (if i < 176 then block160 i else block176 i) else (if i < 208 then block192 i else block208 i)))) else (if i < 336 then (if i < 272 then (if i < 240 then block224 i else (if i < 256 then block240 i else block256 i)) else (if i < 304 then (if i < 288 then block272 i else block288 i) else (if i < 320 then block304 i else block320 i))) else (if i < 384 then (if i < 352 then block336 i else (if i < 368 then block352 i else block368 i)) else (if i < 416 then (if i < 400 then block384 i else block400 i) else (if i < 432 then block416 i else block432 i))))) else (if i < 672 then (if i < 560 then (if i < 496 then (if i < 464 then block448 i else (if i < 480 then block464 i else block480 i)) else (if i < 528 then (if i < 512 then block496 i else block512 i) else (if i < 544 then block528 i else block544 i))) else (if i < 608 then (if i < 576 then block560 i else (if i < 592 then block576 i else block592 i)) else (if i < 640 then (if i < 624 then block608 i else block624 i) else (if i < 656 then block640 i else block656 i)))) else (if i < 784 then (if i < 720 then (if i < 688 then block672 i else (if i < 704 then block688 i else block704 i)) else (if i < 752 then (if i < 736 then block720 i else block736 i) else (if i < 768 then block752 i else block768 i))) else (if i < 832 then (if i < 800 then block784 i else (if i < 816 then block800 i else block816 i)) else (if i < 864 then (if i < 848 then block832 i else block848 i) else (if i < 880 then block864 i else block880 i))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def data : Data := ⟨xr,xc,y,z,value,(fun t j => value (11+t*9+j)),
  fun t k => value (452+t*9+k)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def address (r : ℕ) : Bool := valid data 891 0 49 (r/81) (r/9%9) (r%9) r
end ResearchVerification.Friedland.SquareH2.SparseCell9

end
section
namespace ResearchVerification.Friedland.SquareH2.SparseCell9
open _root_.Friedland.Word.Multiplication.Sparse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0 : ∀ j : Fin 8,address ((0*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1 : ∀ j : Fin 8,address ((1*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2 : ∀ j : Fin 8,address ((2*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3 : ∀ j : Fin 8,address ((3*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4 : ∀ j : Fin 8,address ((4*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5 : ∀ j : Fin 8,address ((5*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6 : ∀ j : Fin 8,address ((6*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7 : ∀ j : Fin 8,address ((7*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8 : ∀ j : Fin 8,address ((8*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9 : ∀ j : Fin 8,address ((9*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10 : ∀ j : Fin 8,address ((10*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11 : ∀ j : Fin 8,address ((11*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12 : ∀ j : Fin 8,address ((12*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13 : ∀ j : Fin 8,address ((13*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14 : ∀ j : Fin 8,address ((14*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15 : ∀ j : Fin 8,address ((15*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16 : ∀ j : Fin 8,address ((16*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17 : ∀ j : Fin 8,address ((17*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18 : ∀ j : Fin 8,address ((18*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19 : ∀ j : Fin 8,address ((19*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20 : ∀ j : Fin 8,address ((20*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21 : ∀ j : Fin 8,address ((21*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22 : ∀ j : Fin 8,address ((22*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23 : ∀ j : Fin 8,address ((23*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24 : ∀ j : Fin 8,address ((24*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25 : ∀ j : Fin 8,address ((25*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26 : ∀ j : Fin 8,address ((26*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27 : ∀ j : Fin 8,address ((27*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28 : ∀ j : Fin 8,address ((28*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29 : ∀ j : Fin 8,address ((29*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30 : ∀ j : Fin 8,address ((30*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31 : ∀ j : Fin 8,address ((31*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32 : ∀ j : Fin 8,address ((32*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33 : ∀ j : Fin 8,address ((33*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34 : ∀ j : Fin 8,address ((34*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35 : ∀ j : Fin 8,address ((35*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36 : ∀ j : Fin 8,address ((36*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37 : ∀ j : Fin 8,address ((37*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38 : ∀ j : Fin 8,address ((38*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39 : ∀ j : Fin 8,address ((39*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40 : ∀ j : Fin 8,address ((40*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41 : ∀ j : Fin 8,address ((41*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42 : ∀ j : Fin 8,address ((42*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43 : ∀ j : Fin 8,address ((43*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44 : ∀ j : Fin 8,address ((44*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45 : ∀ j : Fin 8,address ((45*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46 : ∀ j : Fin 8,address ((46*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47 : ∀ j : Fin 8,address ((47*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48 : ∀ j : Fin 8,address ((48*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49 : ∀ j : Fin 8,address ((49*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50 : ∀ j : Fin 8,address ((50*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51 : ∀ j : Fin 8,address ((51*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52 : ∀ j : Fin 8,address ((52*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53 : ∀ j : Fin 8,address ((53*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54 : ∀ j : Fin 8,address ((54*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55 : ∀ j : Fin 8,address ((55*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56 : ∀ j : Fin 8,address ((56*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57 : ∀ j : Fin 8,address ((57*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58 : ∀ j : Fin 8,address ((58*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59 : ∀ j : Fin 8,address ((59*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60 : ∀ j : Fin 8,address ((60*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61 : ∀ j : Fin 8,address ((61*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62 : ∀ j : Fin 8,address ((62*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63 : ∀ j : Fin 8,address ((63*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part64 : ∀ j : Fin 8,address ((64*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part65 : ∀ j : Fin 8,address ((65*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part66 : ∀ j : Fin 8,address ((66*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part67 : ∀ j : Fin 8,address ((67*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part68 : ∀ j : Fin 8,address ((68*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part69 : ∀ j : Fin 8,address ((69*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70 : ∀ j : Fin 8,address ((70*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part71 : ∀ j : Fin 8,address ((71*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part72 : ∀ j : Fin 8,address ((72*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part73 : ∀ j : Fin 8,address ((73*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part74 : ∀ j : Fin 8,address ((74*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part75 : ∀ j : Fin 8,address ((75*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part76 : ∀ j : Fin 8,address ((76*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77 : ∀ j : Fin 8,address ((77*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part78 : ∀ j : Fin 8,address ((78*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part79 : ∀ j : Fin 8,address ((79*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part80 : ∀ j : Fin 8,address ((80*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part81 : ∀ j : Fin 8,address ((81*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part82 : ∀ j : Fin 8,address ((82*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part83 : ∀ j : Fin 8,address ((83*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part84 : ∀ j : Fin 8,address ((84*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part85 : ∀ j : Fin 8,address ((85*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part86 : ∀ j : Fin 8,address ((86*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part87 : ∀ j : Fin 8,address ((87*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part88 : ∀ j : Fin 8,address ((88*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part89 : ∀ j : Fin 8,address ((89*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part90 : ∀ j : Fin 8,address ((90*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part91 : ∀ j : Fin 8,address ((91*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part92 : ∀ j : Fin 8,address ((92*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part93 : ∀ j : Fin 8,address ((93*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part94 : ∀ j : Fin 8,address ((94*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part95 : ∀ j : Fin 8,address ((95*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part96 : ∀ j : Fin 8,address ((96*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part97 : ∀ j : Fin 8,address ((97*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part98 : ∀ j : Fin 8,address ((98*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part99 : ∀ j : Fin 8,address ((99*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part100 : ∀ j : Fin 8,address ((100*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part101 : ∀ j : Fin 8,address ((101*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part102 : ∀ j : Fin 8,address ((102*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part103 : ∀ j : Fin 8,address ((103*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part104 : ∀ j : Fin 8,address ((104*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part105 : ∀ j : Fin 8,address ((105*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part106 : ∀ j : Fin 8,address ((106*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part107 : ∀ j : Fin 8,address ((107*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part108 : ∀ j : Fin 8,address ((108*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part109 : ∀ j : Fin 8,address ((109*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part110 : ∀ j : Fin 8,address ((110*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part111 : ∀ j : Fin 8,address ((111*8+j.val)%891)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows (r : Fin 891) : address r.val=true := by
  have h : ∀ b : Fin 112, ∀ j : Fin 8, address ((b.val*8+j.val)%891)=true := by
    intro b
    fin_cases b
    · exact part0
    · exact part1
    · exact part2
    · exact part3
    · exact part4
    · exact part5
    · exact part6
    · exact part7
    · exact part8
    · exact part9
    · exact part10
    · exact part11
    · exact part12
    · exact part13
    · exact part14
    · exact part15
    · exact part16
    · exact part17
    · exact part18
    · exact part19
    · exact part20
    · exact part21
    · exact part22
    · exact part23
    · exact part24
    · exact part25
    · exact part26
    · exact part27
    · exact part28
    · exact part29
    · exact part30
    · exact part31
    · exact part32
    · exact part33
    · exact part34
    · exact part35
    · exact part36
    · exact part37
    · exact part38
    · exact part39
    · exact part40
    · exact part41
    · exact part42
    · exact part43
    · exact part44
    · exact part45
    · exact part46
    · exact part47
    · exact part48
    · exact part49
    · exact part50
    · exact part51
    · exact part52
    · exact part53
    · exact part54
    · exact part55
    · exact part56
    · exact part57
    · exact part58
    · exact part59
    · exact part60
    · exact part61
    · exact part62
    · exact part63
    · exact part64
    · exact part65
    · exact part66
    · exact part67
    · exact part68
    · exact part69
    · exact part70
    · exact part71
    · exact part72
    · exact part73
    · exact part74
    · exact part75
    · exact part76
    · exact part77
    · exact part78
    · exact part79
    · exact part80
    · exact part81
    · exact part82
    · exact part83
    · exact part84
    · exact part85
    · exact part86
    · exact part87
    · exact part88
    · exact part89
    · exact part90
    · exact part91
    · exact part92
    · exact part93
    · exact part94
    · exact part95
    · exact part96
    · exact part97
    · exact part98
    · exact part99
    · exact part100
    · exact part101
    · exact part102
    · exact part103
    · exact part104
    · exact part105
    · exact part106
    · exact part107
    · exact part108
    · exact part109
    · exact part110
    · exact part111
  let b : Fin 112 := ⟨r.val/8,by omega⟩
  let j : Fin 8 := ⟨r.val%8,by omega⟩
  have e : (b.val*8+j.val)%891=r.val := by simp only [b,j];omega
  exact e ▸ h b j
end ResearchVerification.Friedland.SquareH2.SparseCell9

end
section
namespace ResearchVerification.Friedland.SquareH2.SparseCell9
open _root_.Friedland.Word.Multiplication.Sparse

open ResearchVerification.Friedland.SquareH2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowIndex : Row 11 9 ≃ Fin 891 :=
  ((Equiv.refl (Fin 11)).prodCongr finProdFinEquiv).trans finProdFinEquiv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness : DistinguishedGrid.Witness (A:=Fin 11) (B:=Fin 9) (0 : Fin 49) := by
  refine cell_witness 0 data rowIndex.symm ?_ ?_ ?_
  · simp [Col,MiniCell.CellCol]
  · decide +kernel
  · rintro ⟨i,j,k⟩
    have hp := all_rows (rowIndex (i,j,k))
    have hi : (rowIndex (i,j,k)).val/81=i.val := by
      change (k.val+9*j.val+81*i.val)/81=i.val
      omega
    have hj : (rowIndex (i,j,k)).val/9%9=j.val := by
      change (k.val+9*j.val+81*i.val)/9%9=j.val
      omega
    have hk : (rowIndex (i,j,k)).val%9=k.val := by
      change (k.val+9*j.val+81*i.val)%9=k.val
      omega
    unfold address at hp
    rw [hi,hj,hk] at hp
    exact hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square : SquareWidthAnchors.BoundedSquare 11 441 :=
  DistinguishedGrid.bounded 11 9 49 441 0 (by decide) (by decide) witness
end ResearchVerification.Friedland.SquareH2.SparseCell9

end

open ResearchVerification.Friedland.SquareH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact SparseCell9.square
