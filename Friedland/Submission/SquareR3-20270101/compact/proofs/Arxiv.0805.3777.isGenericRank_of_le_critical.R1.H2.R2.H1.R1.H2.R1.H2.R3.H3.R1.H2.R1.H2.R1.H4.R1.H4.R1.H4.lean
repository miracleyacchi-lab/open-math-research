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
namespace ResearchVerification.Friedland.SquareH2.SparseCell11
open _root_.Friedland.Word.Multiplication.Sparse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xr (t i : ℕ) : ℕ := (0x2f4cfe4bf404a655ec3786bf9fac00000561492e5e7b5647561e321c64b18000022f9bd28aa70e15ee68cf1e34eae00000363b94632682dbd8f43ab890161800002e33626238ed0e03ddb7c8deb811000007ede2d2115a847182e7fae4f86f8000004397fd1c00da52951f3f9a28e6400000b6692d3124d95fee416cd6770808000038e62a37825dbace916e3de710fc00000efae1d9e8a5ee5eb061ebe4f34f4000012562b27f400a0dfbec2fba3109100000ec61af329aaa5be17cce25b5c27c000028365987869ca2d9b1e3371cf7e400000562439253319c134c719baabddac00001fb0bafe46a47bbb9f7ed5635c2c00000bf4674b7c230444e231fe5ea3fa800003dc7d6b61afcc2b909f2d792dfdf000003b9cda52a79873cdb287f418fd9800001d948de14863d51fdb38d917203a000000308bb3051b1457d4885c399b79000003d421c7e05b34f4d5c480ec29561000007d07daf8087a7d6d346b72ec37fc000005e90d46afe81f265e1694ca3df100000bfed26dda5bbfe5993b79d5badec00000a7afe203944528e8aa39fff881300000373919618f759c042f73609d631000003550836d8688ababee7013d468cf0000087d61694f09f258c342a1b4ec1180000143504c5cb147a17ce6da872e4eb00000d9713de53ca0b0e22d752a28953800001815949ce261db6cf424960b17c600000908bebf10bd2fb06c4616f03f7d400003d8ae8b5139779a2064e1861123000000b800e2320bc81281f6f9192bb3e4000030496e5b7f81f770ab6355d4124c000000d283baf64bacb29c166537928e80000121da52e108831ac1a6d52d8da22000005db514af9e011366f6e2d2b0599800003788c52c739dc74f3262924e1a940000081bb1380a62eec21261f8fc9ca2000000bf6ceb9c8e78d6e68fc2423c52b00000d815b2c966384b48702a32c10b340000067a79f4a0649d9f51ebc823a03f000002f975ea2141c0225acc2a780ab7000000812e3e946c647e23eea346d0f2a000002536278b3f064f4760799c6efce800001d82083449b8b885b42cc6bee761000004785125d0d0b02588b7ee9f8d1e4000027e06dfbe9f0a7f19abda1e4dd9b00000f955340877261058d942ef0392600000025a7233f56a055cfb8f73dece70000006311e14b41a86b65a2c7edf80c7c00003757f616b62efaecac112252cf5000000b7ced5070869622e86a41212240400002f6f9e8b3534bae460f90da11dd9000006e1223380db63854a343b01ac378000021a0bd5628cbe61ea584f3ce19d000000c1505dd93f0dd9a038f632c66c580000230ae2f666ce1f81d6a5ec9b03ef000009d75409195bcc6674dd84f8f305c00000000000000000000000000000000004010000000000000000000000000000010040000000000000000000000000000040100000000000000000000000000000100400000000000000000000000000000401000000000000000000000000000001004000000000000000000000000000004010000000000000000000000000000010040000000000000000000000000000040100000000000000000000000000000100400000000000000000000000000000001 >>> (10*(t*13+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def xc (t i : ℕ) : ℕ := (0xca106f4b51ff8f65c7adcdef22b00000742a2877be60474468a45eb6c56c00003e5bf15421d21d99b1516a7ddf21000009b8c1cfab724651baedabc5e5cc000003b18a5674ad2d0a4f7152ebed6c1000006751b80e35bbab3f16020334f82c00000e8a17a418da889d4b5f1360d9170000042c720a82bde3290f95b893d78800000303efc32ac0da02c4d6fb5d2529600000247b05609121981d34c59af0acc800000cbad5e09cc452469e1eb741caa900000ab52b5a079a7c25639045f332dfc00000e59c51c2eae3b34ddbeefaa0f28000005d3231d58cf09a2ea15d1b30235000002cb78a3283fb540141164e590da8000000116e3ddd7ab1a0c65fbdc0df1bc00000e0312ca1f3e3515571bef38e48d00000aa8a56292537a4e52255f548edf40000056e882dc5b6ef285dbef235be56000000ff3a20e92d431da31488e70afc000001d2a9075b4b55c866cc988773ba400000c86a6548195c8af28f28a25984a800003b8824a251df93050a010e92e9e1000009c4441ad001f242e75bf2f402a38000015e4d7d038770499b3ef22b63ba8000006a02121ee193e47290c43748864c000023024425d1adad3addd960874b2700000458dca99a90350a2c27deb0dfd8c00002237a0c2e46d83fe566ad8e2d28a00000b76e5167b5864ad5c228058115b400001ee31241b8efd426828222f8d26400000ea9252ac07d1ee25e9d9ab650ee4000005c802bff17d1b96880187f92054000000d5c01dd700b0db280612ad0623800002d55b2fc565617ba2d917e079aea00000dd738006485645128bec6404944400001e040d946414f41ab477ab6a40d100000a4df7b75128f78ab8282b553a6540000373d230e3ebc05ac09862fd7f5b800000223dbeaeda8139a5374992bcd43400001c96ebe12ca899b3182f2a7c9324000001d4f0d5a475c6aff2c11becd493c00003b7653957a81a6a3b3cbbcd529b4000006557fc5d5141babe462007c8ab7c000000ee059fb662c5852df305b5d19a00000b83962edfe0a8f599291207c393c0000089e9a8960accf47671d574595a8000009da5cfa07b2ef531471fc355ac7800003949da851d349bd57d5ab0aa5ece000003debc2c1d4bc806ed708c2999c4400003d3bedb823ae8dcd8257f5ce87db000006fe05028294fae1a1378cb38fb4400000e071e0e0b15e439a0cd57ea76a4000003dc7aa609eaaefae342289cd28d000003d2f94a4918d250fe6172b453ab50000078d93b8ae08bdbd001c2c27a7fbc000002e48c8dc4e47244940061edf8950000062229d4df6449c4f9baa3046e00400001f1e7201e6f5de053e094cde610900000283a08467987b52c4b26a99a3d6c00000000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000000004000000000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000000001 >>> (10*(t*13+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def y (t i : ℕ) : ℕ := (0x10000000000000000000000000004000000000000000000000000001000000000000000000000000000400000000000000000000000000100000000000000000000000000032bcd000000000000000000000000da7e0000000000000000000000367e1000000000000000000000005c10e00000000000000000000001ad58400000000000000000000003145e00000000000000000000000b5c7800000000000000000000000047400000000000000000000001c834c000000000000000000000089b98000000000000000000000018e8c8000000000000000000000000000762190000000000000000000000144bc000000000000000000000005b07a00000000000000000000003f08980000000000000000000000e516a000000000000000000000010efb000000000000000000000006e33200000000000000000000003a8ad40000000000000000000000f084200000000000000000000002beb18000000000000000000000005558000000000000000000000000000314cf400000000000000000000002fb1a0000000000000000000000127e0c0000000000000000000000a4c7e00000000000000000000002ffd300000000000000000000000c9c8400000000000000000000000e24980000000000000000000000e46a500000000000000000000001778a800000000000000000000009df0100000000000000000000003086dc000000000000000000000000000d2d080000000000000000000000149a1800000000000000000000006b80500000000000000000000000f187c00000000000000000000005a8a9000000000000000000000008f1680000000000000000000000c8e5d00000000000000000000000c42240000000000000000000000c9f76000000000000000000000006f2340000000000000000000000c45e100000000000000000000000000010c9e00000000000000000000000390fa000000000000000000000011a0bc0000000000000000000000871c200000000000000000000001517340000000000000000000000c0c8d00000000000000000000001aa95c00000000000000000000004e4f700000000000000000000001ca9700000000000000000000000c87e200000000000000000000001d459c00004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004010000100001000010000100001 >>> (10*(t*11+i))) % 1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z (t i : ℕ) : ℕ := (0x1000000000000000000000000000400000000000000000000000000100000000000000000000000000040000000000000000000000000010000000000000000000000000000434780000000000000000000000810a400000000000000000000000ee74c00000000000000000000000ac9f0000000000000000000000339cb80000000000000000000000c35d500000000000000000000003523a00000000000000000000000c55ef00000000000000000000000d36f000000000000000000000003044d00000000000000000000002450540000000000000000000000000006f45b0000000000000000000000039da80000000000000000000000f5af60000000000000000000000274d5c0000000000000000000000707bd0000000000000000000000212a900000000000000000000000f9dbc0000000000000000000000036c080000000000000000000000a945a0000000000000000000000008ce80000000000000000000000df08100000000000000000000000000013dce400000000000000000000001121c000000000000000000000018fce000000000000000000000004c51800000000000000000000001ea2a000000000000000000000003001300000000000000000000001947440000000000000000000000e52c40000000000000000000000375fac0000000000000000000000cfdfa00000000000000000000003d18a0000000000000000000000000000ce7b20000000000000000000000098bf80000000000000000000000fbf9e00000000000000000000002c61300000000000000000000000b4db2000000000000000000000021ba900000000000000000000000b467800000000000000000000001847700000000000000000000000313290000000000000000000000218000000000000000000000000010fbc00000000000000000000000000027cb7000000000000000000000002a25100000000000000000000002fa13c00000000000000000000005681b000000000000000000000008dc580000000000000000000000b8a4500000000000000000000001074ac0000000000000000000000dcc40000000000000000000000025ed840000000000000000000000128c600000000000000000000002d881000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004000000000000000000000000000004010000100001000010000100001 >>> (10*(t*11+i))) % 1024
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
def rows0 : List ℕ := [decompress 0x1c6008d50043e8021d001 4,decompress 0x3a8021bc01 2,decompress 0x1c6008d80043e8021d801 4,decompress 0x3b8021c001 2,decompress 0x1c6008db0043e8021e001 4,decompress 0x3c8021c401 2,decompress 0x1c6008de0043e8021e801 4,decompress 0x3d8021c801 2,decompress 0x1c6008e20043e8021f001 4,decompress 0x3f0021cc01 2,decompress 0xe30043f8021f401 3,decompress 0x4480220001 2,decompress 0x20401 1,decompress 0x4480220801 2,decompress 0x20c01 1,decompress 0x4480221001 2,decompress 0x21401 1,decompress 0x4480221801 2,decompress 0x21c01 1,decompress 0x4480222001 2,decompress 0x22801 1,decompress 0x4580222401 2,decompress 0x1c6008d50044a80223001 4,decompress 0x468021bc01 2,decompress 0x1c6008d80044a80223801 4,decompress 0x478021c001 2,decompress 0x1c6008db0044a80224001 4,decompress 0x488021c401 2,decompress 0x1c6008de0044a80224801 4,decompress 0x498021c801 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows30 : List ℕ := [decompress 0x1c6008e20044a80225001 4,decompress 0x4b0021cc01 2,decompress 0xe30044b80225401 3,decompress 0x5080226001 2,decompress 0x26401 1,decompress 0x5080226801 2,decompress 0x26c01 1,decompress 0x5080227001 2,decompress 0x27401 1,decompress 0x5080227801 2,decompress 0x27c01 1,decompress 0x5080228001 2,decompress 0x28801 1,decompress 0x5180228401 2,decompress 0x1c6008d50045680229001 4,decompress 0x528021bc01 2,decompress 0x1c6008d80045680229801 4,decompress 0x538021c001 2,decompress 0x1c6008db004568022a001 4,decompress 0x548021c401 2,decompress 0x1c6008de004568022a801 4,decompress 0x558021c801 2,decompress 0x1c6008e2004568022b001 4,decompress 0x570021cc01 2,decompress 0xe3004578022b401 3,decompress 0x5c8022c001 2,decompress 0x2c401 1,decompress 0x5c8022c801 2,decompress 0x2cc01 1,decompress 0x5c8022d001 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows60 : List ℕ := [decompress 0x2d401 1,decompress 0x5c8022d801 2,decompress 0x2dc01 1,decompress 0x5c8022e001 2,decompress 0x2e801 1,decompress 0x5d8022e401 2,decompress 0x1c6008d5004628022f001 4,decompress 0x5e8021bc01 2,decompress 0x1c6008d8004628022f801 4,decompress 0x5f8021c001 2,decompress 0x1c6008db0046280230001 4,decompress 0x608021c401 2,decompress 0x1c6008de0046280230801 4,decompress 0x618021c801 2,decompress 0x1c6008e20046280231001 4,decompress 0x630021cc01 2,decompress 0xe30046380231401 3,decompress 0x6880232001 2,decompress 0x32401 1,decompress 0x6880232801 2,decompress 0x32c01 1,decompress 0x6880233001 2,decompress 0x33401 1,decompress 0x6880233801 2,decompress 0x33c01 1,decompress 0x6880234001 2,decompress 0x34801 1,decompress 0x6980234401 2,decompress 0x1c6008e10046a80235001 4,decompress 0x6b0021bc01 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows90 : List ℕ := [decompress 0x1c6008e10046c00235c01 4,decompress 0x6c8021c001 2,decompress 0x1c6008e10046d80236801 4,decompress 0x6e0021c401 2,decompress 0x1c6008e10046f00237401 4,decompress 0x6f8021c801 2,decompress 0x1c6008e20047080238001 4,decompress 0x720021cc01 2,decompress 0xe50047180238401 3,decompress 0x7780239801 2,decompress 0x39c01 1,decompress 0x778023a001 2,decompress 0x3a401 1,decompress 0x778023a801 2,decompress 0x3ac01 1,decompress 0x778023b001 2,decompress 0x3b401 1,decompress 0x778023b801 2,decompress 0x3c001 1,decompress 0x788023bc01 2,decompress 0x7180235401 2,decompress 0x1bc01 1,decompress 0x7180236001 2,decompress 0x1c001 1,decompress 0x7180236c01 2,decompress 0x1c401 1,decompress 0x7180237801 2,decompress 0x1c801 1,decompress 0x7180238801 2,decompress 0x1cc01 1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows120 : List ℕ := [decompress 0x38c01 1,decompress 0x740040080200001 3,decompress 0x3a80203001 2,decompress 0x760040b80200001 3,decompress 0x3b80208801 2,decompress 0x780041680200001 3,decompress 0x3c8020e001 2,decompress 0x7a0042180200001 3,decompress 0x3d80213801 2,decompress 0x7c0042c80200001 3,decompress 0x3f00219001 2,decompress 0x3f80200001 2,decompress 0x4000200801 2,decompress 0x4080203401 2,decompress 0x4100206001 2,decompress 0x4180208c01 2,decompress 0x420020b801 2,decompress 0x428020e401 2,decompress 0x4300211001 2,decompress 0x4380213c01 2,decompress 0x4400216801 2,decompress 0x4500219401 2,decompress 0x22c01 1,decompress 0x8c0040180200001 3,decompress 0x4680203801 2,decompress 0x8e0040c80200001 3,decompress 0x4780209001 2,decompress 0x900041780200001 3,decompress 0x488020e801 2,decompress 0x920042280200001 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows150 : List ℕ := [decompress 0x4980214001 2,decompress 0x940042d80200001 3,decompress 0x4b00219801 2,decompress 0x4b80200001 2,decompress 0x4c00201001 2,decompress 0x4c80203c01 2,decompress 0x4d00206801 2,decompress 0x4d80209401 2,decompress 0x4e0020c001 2,decompress 0x4e8020ec01 2,decompress 0x4f00211801 2,decompress 0x4f80214401 2,decompress 0x5000217001 2,decompress 0x5100219c01 2,decompress 0x28c01 1,decompress 0xa40040280200001 3,decompress 0x5280204001 2,decompress 0xa60040d80200001 3,decompress 0x5380209801 2,decompress 0xa80041880200001 3,decompress 0x548020f001 2,decompress 0xaa0042380200001 3,decompress 0x5580214801 2,decompress 0xac0042e80200001 3,decompress 0x570021a001 2,decompress 0x5780200001 2,decompress 0x5800201801 2,decompress 0x5880204401 2,decompress 0x5900207001 2,decompress 0x5980209c01 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows180 : List ℕ := [decompress 0x5a0020c801 2,decompress 0x5a8020f401 2,decompress 0x5b00212001 2,decompress 0x5b80214c01 2,decompress 0x5c00217801 2,decompress 0x5d0021a401 2,decompress 0x2ec01 1,decompress 0xbc0040380200001 3,decompress 0x5e80204801 2,decompress 0xbe0040e80200001 3,decompress 0x5f8020a001 2,decompress 0xc00041980200001 3,decompress 0x608020f801 2,decompress 0xc20042480200001 3,decompress 0x6180215001 2,decompress 0xc40042f80200001 3,decompress 0x630021a801 2,decompress 0x6380200001 2,decompress 0x6400202001 2,decompress 0x6480204c01 2,decompress 0x6500207801 2,decompress 0x658020a401 2,decompress 0x660020d001 2,decompress 0x668020fc01 2,decompress 0x6700212801 2,decompress 0x6780215401 2,decompress 0x6800218001 2,decompress 0x690021ac01 2,decompress 0x34c01 1,decompress 0xd40040480200001 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows210 : List ℕ := [decompress 0x6b00205001 2,decompress 0xd70040f80200001 3,decompress 0x6c8020a801 2,decompress 0xda0041a80200001 3,decompress 0x6e00210001 2,decompress 0xdd0042580200001 3,decompress 0x6f80215801 2,decompress 0xe00043080200001 3,decompress 0x720021b001 2,decompress 0x7280200001 2,decompress 0x7300202801 2,decompress 0x7380205401 2,decompress 0x7400208001 2,decompress 0x748020ac01 2,decompress 0x750020d801 2,decompress 0x7580210401 2,decompress 0x7600213001 2,decompress 0x7680215c01 2,decompress 0x7700218801 2,decompress 0x780021b401 2,decompress 0x3c401 1,decompress 0x580200001 2,decompress 0x5801 1,decompress 0x1080200001 2,decompress 0xb001 1,decompress 0x1b80200001 2,decompress 0x10801 1,decompress 0x2680200001 2,decompress 0x16001 1,decompress 0x3180200001 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows240 : List ℕ := [decompress 0x1b801 1,decompress 0x1 1,decompress 0x48699a421b9208c690268c7f6a23e8c71ef1f8f327c77e423a83d1ccb949af9a4c11d25b8e9285a4921524893d23b8e91b6148a012444951d33676001 23,decompress 0x2441a321e6690a6e48331a403511f8638f98fc7a93e3c7211d81e8e85ca4dcb9262a892dfa49598a49dc12466c91d8d48d2f2456dd2261a8e9e3 22,decompress 0x15e1a2aee66574632b918d5c63eade4f56dc82b50795a172ac0dc552d41ed850f61b47af673d5041e9874f436079f303cd971e5f14f224076001 22,decompress 0xf6e027b2103d6cd1eadacf4b487a27d3cfeb1e6424f2adc792ab3c6689e2998f09b8780c63bed41de18ceee3e7724f3b7c81da078ec97273b99 22,decompress 0x49d3464dccd264dc92e634956a2498c72471f91f27c8de424583d224b963bc3b1cdb58d89cc6b476335531892d8bb7ac59cd62abe314cc989c7676001 23,decompress 0x24f1a3272669346e49831a4b351250639258fc9093e477212301e9145cb1d61d8e65ac6d53635f6319cb18c7c2c5f6062c79b157198a106c4c9d 22,decompress 0x4b334658ccd2bcdc95a634ab6a254e3f29e4f94bc84a218e5083d27cb974369ba0835cf9e6e789a73be8b9ca45cdd32e6859732f6b98e55cb96076001 23,decompress 0x25a1a32ca669606e4ae31a563512ab1f95127ca6e42520c728c1e9405cba12edd0386e7fef73cbeb9db99ce430e6ceb73400b99051cc18ae5dab 22,decompress 0x4c934663ccd314dc986634c16a25f8c72f71f97727cb9e425b83d2d4b981e7b40e57e06e2b03142817ccc0a88604e370218c80e91c065a202a7276001 23,decompress 0x2651a33226698c6e4c431a613513006397d8fcbc93e5d7212e01e96c5cc0fb7e0755d035408186b40bd1a050ed027cd811a0c07542030cf0179c 22,decompress 0x7600131a6898c998c59b8628c6312d418818cc3e3e61a4f30bc8184078c197260a2b302ad980c84bfe605fac1 17,decompress 0x24300721137905a5c815e23fe991f5b28f76fc79ec63bcad1d5a08e7512577cd2b08e955c74a82d25393d29054945c74a1b0a4f0092724a8ed9b 22,decompress 0x2442f121c0390a9bc83d2e406991f9b28f96fc7aec63c4ad1d9a08e951257cb92b2a8955fa4a998a53cd9296e09458d4a12f24f6dd2761a8ede3 22,decompress 0xaf17857601abad2d5cb64ae2df56fd8ab69595ab40ad2a25670a2b236958eceac13755f0eaae6c156e60ab32e557e2aaa82154e98aa120 21,decompress 0x159e02aca10562cd2af691574faab7d655884aab5b9556d6aa2ab3c6bc1e200cf0a6e7834b3bfa61de6c8eedbe773b13b72b1da680ecd4473f99 22,decompress 0x24eaf126c039329bc97d2e4ae9924db29236fc8fec646cad22da091351328e1d93edac984e64ba3b24aa991b7ac89cd642be320cc98fc96c7a3b 22,decompress 0x24f2f1270039349bc98d2e4b699251b29256fc90ec6474ad231a09155132861d93e5ac995364bf6324cb191ec0c88f3642e332020d8ffc2c789d 22,decompress 0x259af12c40395e9bcadd2e55e992a6df94fd8ca595a51365285a093f513acb4dd5c1aea8f37524d3a8f45d3d22e9a9974a2cba47b5d1f2ae88b0 22,decompress 0x25a2f12c8039609bcaed2e566992aadf951d8ca695a5236528da0941513ac2edd5b86eabef752beba8b99d3c30e98eb74a00ba4051d198ae89ab 22,decompress 0x264af131c0398a9bcc3d2e60e992fdb297b6fcbbec65ccad2dda096b5141a3da0ce2b0614282fccc168860aabf0531b826c641248e08ad104139 22,decompress 0x2652f13200398c9bcc4d2e61699301b297d6fcbcec65d4ad2e1a096d5141ab7e0ca81060d682fa34161da0ad5d053cd827a0c12542088cf0439c 22,decompress 0x31abc18c00cc5a6e62b4b313a61886c8c3dbe61bb130b2b184680c1d444aa2b252ad928c8493e6049ac1 16,decompress 0x4e0ad26fee5375e69b7b14da8b66bd5b3549a9a717ccfe566724f333a84c2f9a6011d2fb8e9785a4bb27a5c0a92db8e96b614b2012584951e33676001 23,decompress 0x270d69379e69b9b14d949e6c55b3589a9a917cd2e5668ee53422d99bd4261cb9302a897dfa4bd98a5dcd92e6e096d8d4b52f2596dd2c61a8f1e3 22,decompress 0x31256988f72c44f3621d8b1045b87d27c3d56e1d26b0e45f86f95c35d461736b0aecf84e08c230ee106c307e618372ec170a609f14fca4076001 22,decompress 0x30bc218559ac27b5e11693084fb83fd6c1a84e0bc0704adc7e6ab3f1b91f7798fb45a7d5273e95a1f3ab4f96c47c49a3e1179efe54f775074399 22,decompress 0x4f8ad27bee53d5e69e5b14f18b677a4f3b6ad9d517ce7e567213538fa8667c3b32db59889ccc34765f5532e92d96b7acb1cd656be32acc994c7676001 23,decompress 0x27b3cd3d3629e716cf049e7755b3b09a9d717ce9e56746e539ba89cb5a33361d9965acc553661f632fcb1977c2cb76065879b2b71995106ca49d 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows270 : List ℕ := [decompress 0x514ad2896e5441e6a1db150c8b68524f422ada0c4d5048be8172b403a876f69bb6835da9e6ed09a767e8bb2a45d8d32ec05975ef6baee55d696076001 23,decompress 0x28ad6944f72a22f350fd8a86c5b42d27a1356d0726a82c5f40f95a03d43b72eddb386ed7ef768bebb3b99d9430ec4eb76000baf051d718aeb5ab 22,decompress 0x52aad2946e5499e6a49b15228b69024f47aada384d51a8be8c72b45ba884a7b42457e11e2b08942843ccc208860fb190792383b8dc1c5a20da7276001 23,decompress 0x295d694a772a4ef3525d8a91c5b48527a3f56d1d26a8dc5f46795a2fd4425b7e1255d08d408446b421d1a100ed07f4183ca841df360e0cf06f9c 22,decompress 0x7600133b5a19cdc8cdbcc66b623331699849ccbd5a6589a32b17994e54c9f5064a2b322ad990c84c7e6063ac1 17,decompress 0x27034b37d259bad5cdb40a6d4c135e7a9aae44d3d1267a7533aed9997e26b7cd3508e9a5c74d02d26793d33054995c74c9b0a630093124a8f59b 22,decompress 0x270b4b379ab9b8814d9bb66c4f5359c89a9a24d24ea68a4b3426099b7e26bcb9352a89a5fa4d198a67cd9336e09958d4c92f2636dd3161a8f5e3 22,decompress 0x1891a5c4692e226af10a0588260c3f76e1e9eb0eb9187344c369d61abf30cc29860dac2db3e148230943b83b2ec19e2e0acc3043607e920 21,decompress 0x30ce0386210c2ccd614daf0934983909c18b760af5b044fa7eaab3f0929f76acfb4c07d6ed3e8d29f39e8f92047c5c83e1a21ef4e8f75f874799 22,decompress 0x27c34b3dd259ead5cf240a78cc13beed9db3d4ead1273a75391c89c77e33ee1d9eedacf04e677a3b3aaa99cb7ace1cd66ebe336cc99ac96cd23b 22,decompress 0x27b3573d1029e7304f0bb6774f53b1c89d7a24e94ea7424b39afc9cad2b3e61d9ee5acf153677f633acb19cec0ce0f366ee333620d9afc2cd09d 22,decompress 0x28a34b44925a20d5d0e40a864c142aeda113d506722826894093aa017e3c2b4de0c1af00f377e4d3bef45ded22ef2997762cbba7b5dcf2aee0b0 22,decompress 0x28ab4b44d25a22d5d0f40a86cc142eeda133d50772282e8940d3aa037e3c22ede0b86f03ef77ebebbeb99dec30ef0eb77600bba051dc98aee1ab 22,decompress 0x29534b4a125a4cd5d2440a914c1482eda3d3d51c7228d6894613aa2d7e43057e17a850bb9985b10c2cc56159ed0ab1b852c642848e13ad109939 22,decompress 0x295b4b4a525a4ed5d2540a91cc1486eda3f3d51d7228de894653aa2f7e430aba179ad0bb4685a3b42c50215dbf0abcd853a0c28542138cf09b9c 22,decompress 0x33ad299c494cdb566690233330198bb4cbcf4659c832ba21944e8c9df84be2b25cad92dc84966604aec1 16,decompress 0x5408169f74d4f251a753e5381269b20f4d22ea6509530f32971054b08f4eaf9a7411d39b8e9c85a4e327a700a937b8e9bb614da0126c4951f33676001 23,decompress 0x2a0c0b4ffa6a7b28d3b9f29c8934dd07a6b1753384a98f994bc82a5a47a75cb93a2a89cdfa4e598a71cd9386e09bd8d4dd2f26d6dd3661a8f9e3 22,decompress 0x168c0ab43a659f28ace9f166892b3107597172ca84964f98b208258e47a0f851071b4837674190420b875053608273041197207f150324076001 22,decompress 0x107e0283a1041acd20cdad05b4882a7d413eb20842503adc81aab40b02a04e9901ca280a7c40224a0041cffc5c7fa123fbe61fc208fd91e74b99 22,decompress 0x556816aa74d54a51aa13e54e126a620f52a2ea9109546f32a21055088f693c3b48db5a389cd1b4768b5534492da1b7ad09cd682be340cc99fc7676001 23,decompress 0x2abc0b557a6aa728d519f2a789353507a971754984aa3f9951482a8647b4961da465ad1d5368df6345cb1a27c2d0f6068479b41719a0106cfc9d 22,decompress 0x56c816b574d5a251acd3e564126b120f5822eabd0955cf32ad1055608f79b69bcc835e59e6f289a793e8bc8a45e3d32f185978af6bc4e55e196076001 23,decompress 0x2b6c0b5afa6ad328d679f2b289358d07ac31755f84aaef9956c82ab247bcd2ede6386f2fef794bebc9b99e4430f1ceb78c00bc5051e218af0dab 22,decompress 0x582816c074d5fa51af93e57a126bc20f5da2eae909572f32b81055b88f876afc3a3da1ce2b0e14286fccc368861ae370d18c86691c325a218a7276001 23,decompress 0x2c1c0b607a6aff28d7d9f2bd8935e507aef1757584ab9f995c482ade47c3baba1d5bf0e5408706b437d1a1b0ed0d7cd869a0c33542190cf0c79c 22,decompress 0x7600135b029ace98d5ca26aa7c352249a841cd3c5c69a1234be61a4208d191e68a2b342ad9a0c84cfe6067ac1 17,decompress 0x2a05454f8fea7948d3ae729c69f4db81a6985d320e2986a74b9c9a586c27f7cd3f08e9f5c74f82d27b93d3d0549e5c74f1b0a770093b24a8fd9b 22,decompress 0x2a0d454fcfea7b48d3be729ce9f4df81a6b85d330e298ea74bdc9a5a6c27fcb93f2a89f5fa4f998a7bcd93d6e09e58d4f12f2776dd3b61a8fde3 22,decompress 0xb46a25a07f2cfa4567738b374f599c0acbc2d65070b2753590e4ac736163428b14da589b3ac38216143ab05b0581982bfcb95f78aaf520 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows300 : List ℕ := [decompress 0x163602b1610588cd2c3dad61348b067d581eb2bf4255f2dcaf6ab40b512043f901d2280b9c403a7a00e04ffe167f8383fba99fc724fd9b074f99 22,decompress 0x2ab545550feaa548d50e72a769f53381a9585d480e2a36a7511c9a846c354e1da9edad484e6a3a3b50aa9a7b7ad39cd69abe34ccc9a5c96d2a3b 22,decompress 0x2abd45554feaa748d51e72a7e9f53781a9785d490e2a3ea7515c9a866c35461da9e5ad49536a3f6350cb1a7ec0d38f369ae334c20da5fc2d289d 22,decompress 0x2b65455a8fead148d66e72b269f58b81ac185d5e0e2ae6a7569c9ab06c3d8b4debc1af58f37aa4d3d4f45e9d22f4a997a22cbd07b5e7f2af38b0 22,decompress 0x2b6d455acfead348d67e72b2e9f58f81ac385d5f0e2aeea756dc9ab26c3d82edebb86f5bef7aabebd4b99e9c30f48eb7a200bd0051e798af39ab 22,decompress 0x2c1545600feafd48d7ce72bd69f5e381aed85d740e2b96a75c1c9adc6c4463da22abf1139988710c42c6e20a851031587ec643e48e1ead10f139 22,decompress 0x2c1d45604feaff48d7de72bde9f5e781aef85d750e2b9ea75c5c9ade6c446b7e22d5d113468863b442f36209ad1014087fa0c3e5421e8cf0f39c 22,decompress 0x35b511ac3f8d5d226ab9c353a79a8e04d3e166983834ba99a4724d19b04d22b266ad932c8498e604c2c1 16,decompress 0x5986a2cb3316500db25a0d90a32c73b1633a0b15e25883d6c373f61242512f9a8811d43b8ea185a50b27a840a941b8ea0b61502012804952033676001 23,decompress 0x2ccb5165d98b2a06d93d06c8d1963dd8b1bd058bf12c49eb61f9fb0b21289cb9442a8a1dfa50d98a85cd9426e0a0d8d5052f2816dd4061a901e3 22,decompress 0x173350b95985c806ae3d05713b0b87c45c07aadf9096c73eb5a8c5a7d0224851119b488b674430ea206c10fc1087b3043b9721cf150da4076001 22,decompress 0x11260288e10444cd221691104fa87f6b43deb21d4250e2dc86eab434d42196610c01a85e8c42da0a157610a74084fc44247aa11e7d0848475399 22,decompress 0x37f6a1beb30dec0d6f3a0b77a31babb0dcbc46e07ab6ee81b6f3edae426bfc3b5edb5ae89cd73476b75535a92dacb7ad61cd6aebe356cc9aac7676001 23,decompress 0x1c0350df9986f806b7ad05bc518dd9d86e9d0373f11b89eadbf9f6d92135f61daf65ad75536b9f635bcb1ad7c2d67606b079b57719ab106d549d 22,decompress 0x5ae6a2d63316a80db51a0da6a32d23b168ba0b41e259e3d6ce73f66a427c769be2835f09e6f809a7bfe8bdea45eed32f70597b6f6bdae55ec96076001 23,decompress 0x2d7b516b598b5606da9d06d3d19695d8b47d05a1f12cf9eb6779fb37213e32edf1386f87ef7c0bebdfb99ef430f74eb7b800bdb051ed18af65ab 22,decompress 0x5c46a2e13317000db7b465bb762dcf416df41b6de25b43d6d973f6c2428a27b45057e27e2b13b9989b10c4c50a25e371298c89291c485a223a7276001 23,decompress 0x2e2b5170d98b8206dbfd06df5196f1d8b75d05b8f12da9eb6cf9fb6321451b7e2855d13d4089da344d1da261ad12fcd895a0c49542240cf11f9c 22,decompress 0x7600137ad41bc660dd81a6eb41373461b8760dbf406dbc436a7a9b4e7cd9c846ca2b362ad9b0c84d7e606bac1 17,decompress 0x2cc49365971b29d2592836c83a963aeab197058a87ac40e961970b089ba937cd4908ea45c75202d28f93d47054a35c7519b0a8b0094524a9059b 22,decompress 0x2ccc9365d71b2bd2593836c8ba963eeab1b7058b87ac48e961d70b0a9ba93cb9492a8a45fa52198a8fcd9476e0a358d5192f28b6dd4561a905e3 22,decompress 0xb9a495cab8ae4e9171c1ab8aea5c30f2e01d16fa6eb78da5bbb3adc8216dc3ab69b05b3982d85c16be5cb59d45ab0a2d4f1569dc0b4920 21,decompress 0x16f420b759a5b9b5adb6916d4fab67d65ae84ad5c056a2dcb4aab43524a195c50c74885dd442d06a15ba90a5c084e1e4243a2115c10826e75799 22,decompress 0x1bfc92df5716f7d2379835bbba8dd6ea6e50f3701d1b75c0db5706d69bb6ae1db4edada04e6cfa3b66aa9b2b7ad91cd6c6be362cc9b0c96d823b 22,decompress 0x1c0492df9716f9d237a835bc3a8ddaea6e970373879b88e8dbd706d89bb6a61db4e5ada1536cff6366cb1b2ec0d90f36c6e336220db0fc2d809d 22,decompress 0x2d74936b171b55d25a8836d33a9692eab45705a087acf0e967170b349bbeeb4df6c1afb0f37d64d3eaf45f4d22fa2997ce2cbe67b5f2f2af90b0 22,decompress 0x2d7c936b571b57d25a9836d3ba9696eab47705a187acf8e967570b369bbee2edf6b86fb3ef7d6bebeab99f4c30fa0eb7ce00be6051f298af91ab 22,decompress 0x2e249370971b81d25bd752dddd56e6e0b6f06db687ada0e96c970b609bc5c57e2da8516b998b310c58c562b9ed15b1b8aac645448e29ad114939 22,decompress 0x2e2c9370d71b83d25bf836df3a96f2eab75705b887ada8e96cd70b629bc5caba2d9ad16b468b23b4585022bdbf15bcd8aba0c54542298cf14b9c 22,decompress 0x37b249bc5c4ddf486ea0d372ea1b8ba8dbdc06da1e36a3a1b45c0d9a6e4e62b270ad937c849b6604d6c1 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows330 : List ℕ := [decompress 0x310739877acc31de614dab08e3d83402c12f5604ff300f6d7f0f0bf06653af9a9c11d4db8ea685a53327a980a94bb8ea5b6152a012944952133676001 23,decompress 0x188b9cc3fd661aef30b6d584f1ec1e0160b7ab037f980fb6bfc785fa3329dcb94e2a8a6dfa53598a99cd94c6e0a5d8d52d2f2956dd4a61a909e3 22,decompress 0x17db9cbebd65f2ef2f86d57bc02bdaf55eaff2f4f6d798f0bc8665e3c7a398511c1b48df6746d042358751a3608cf3046597231f151824076001 22,decompress 0x11ce028e21046ecd236dad1ab488d27d467eb23242518adc8c2ab45ee722e77916f1e8b1b545700a2abd514bfc8a3d644feda261e1128cc75b99 22,decompress 0x5da73aec7ad759deba8dadd2e3ee840373af5b98ff5caf6ee40f171866717c3b8adb5c489ce234770f5538692dc2b7ae11cd706be382cc9c0c7676001 23,decompress 0x2edb9d767d6baeef5d56d6e9f1f74601b9f7adcd7fae5fb772478b8e3338b61dc565ae2553711f6387cb1c37c2e176070879b83719c1106e049d 22,decompress 0x5f073af77ad7b1debd4dade8e3ef3403792f5bc4ff5e0f6eef0f1770667f369bf8835fb9e6fd89a7ebe8bf4a45f9d32fc8597e2f6bf0e55f796076001 23,decompress 0x2f8b9d7bfd6bdaef5eb6d6f4f1f79e01bcb7ade37faf0fb777c78bba333f92edfc386fdfef7ecbebf5b99fa430fcceb7e400bf1051f818afbdab 22,decompress 0x60673b027ad809dec00dadfee3efe4037eaf5bf0ff5f6f6efa0f17c8668ce7b46657e32e2b193998c710c6250a30e371818c8be91c5e5a22ea7276001 23,decompress 0x303b9d817d6c06ef6016d6fff1f7f601bf77adf97fafbfb77d478be633467b7e3355d195408c9a34631da311ad187cd8c1a0c5f5422f0cf1779c 22,decompress 0x7600139ae71ccf58e5bbc729b5393c79c8804e3dea719fe38bed9c41e0e18cc70a2b382ad9c0c84dfe606fac1 17,decompress 0x1883c8c3af861961b0ae5584626c193960907b02f918037abfbe15f878aa77cd5308ea95c75482d2a393d51054a85c7541b0a9f0094f24a90d9b 22,decompress 0x188bc8c3ef861b61b0be5584e26c1d3960b07b03f9180b7abffe15fa78aa7cb9532a8a95fa54998aa3cd9516e0a858d5412f29f6dd4f61a90de3 22,decompress 0xbede45f57c2f9b0d7c72abdd395ed07af5f917a37abcfe15e478af1c4d78428bbcda5ddb3aed8217643abadb05d5982e9cb97478ab9d20 21,decompress 0x178602bbe105dccd2eddad76348bae7d5d5eb2e9425742dcb9eab45ef222eb0d16e268b3954569ca2a83d14fc88a2f844edea26f85129e275f99 22,decompress 0x2ed3c9762f8bad61dd4e56e962774139b9d07dccf92e537b723e1b8c78b96e1dcaedae504e727a3b92aa9c8b7ae41cd71ebe38ecc9c6c96e323b 22,decompress 0x2edbc9766f8baf61dd5e56e9e2774539b9f07dcdf92e5b7b727e1b8e78b9661dcae5ae5153727f6392cb1c8ec0e40f371ee338e20dc6fc2e309d 22,decompress 0x2f83c97baf8bd961deae56f462779939bc907de2f92f037b77be1bb878c04b4e01c1b008f38024d400f45ffd22ffa997fa2cbfc7b5fdf2afe8b0 22,decompress 0x2f8bc97bef8bdb61debe56f4e2779d39bcb07de3f92f0b7b77fe1bba78c042ee01b8700bef802bec00b99ffc30ff8eb7fa00bfc051fd98afe9ab 22,decompress 0x3033c9812f8c0561e00e56ff6277f139bf507df8f92fb37b7d3e1be478c7257e38a851c3998df10c6ec56369ed1b31b8d6c646a48e34ad11a139 22,decompress 0x303bc9816f8c0761e01e56ffe277f539bf707df9f92fbb7b7d7e1be678c72aba389ad1c3468de3b46e50236dbf1b3cd8d7a0c6a542348cf1a39c 22,decompress 0x39af21ccbe0e5d8672b95393899c84e4e3c1e71be438ade9c4f84e19e24fa2b27aad93cc849de604eac1 16,decompress 0x76001221d610fb188730c43411218f990b11c8538e426ae2102d10793c83054415c7209b09030088124a4059b 17,decompress 0x2199710b550853f44233120f9b106dc082b1a4125e206db902c3480bc6403ac1ff630feab87eb0c3f011 16,decompress 0x3b000925eb09258c48eae244c31210449042847cda23db391d8208e43a46db023598119cb88c78a45d20 16,decompress 0x2418091f8408f3344776b238d211b9f48d7ac46509230b7117aac8b758456c6229571136188902244799 16,decompress 0x760012bbd615cb18add5c569862b208958e1cabeda5584e2aba395492ca9b7a549cd2a2be150aa8a7e6453a3b 17,decompress 0x2b0c3957cb4ab2a6557ec2a9f0953d80a91e6545c62a19614f20ca713a50fac28563141ab8a030c4fc11 16,decompress 0x760012dbd616cb18b5d5c5a9862d208968834b39e65989a2cbe8964a44b1d32588592c3699607b4aff2a578b0 17,decompress 0x2d0e1967fbcb32fa596e62c90c1633acb1002584bb2c00a15f314af356523ac28f63146ab8a2b0c51011 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows360 : List ℕ := [decompress 0x760012fbd617cb18bdd5c5e8112f27b17857cbbe2a5d9862eaa1174e64b9c425cb1b2e2c617048cb7ad05b939 17,decompress 0x2f36f978ab8bba805d4d62e9a31731d8b979a5c7412e0a816f19cb7738537ac2996314bab8a530c52411 16,decompress 0x1d80047df583eac61f3570f86187b8223da2b1eaad8f4c8479e603cac1 11,decompress 0x486a12425cf20b4790362c7f7da3ef451ec568f3974770ee3ac371cdcf62400a4db51267c092d4a495c72495192435091ec848c982458712222c8e848 23,decompress 0x24458b21e8490b73c83d1e403ed1fba28f82b47acba3c0771da1b8e8e7a4dcad2655c92fe7494cea494a1242ba91d6c48c21245775222748eace 22,decompress 0x189002af2c5577422bad1d5cf44ae05656f972b60ed5ac36ad1cf56173aa97d8f69ba7b2a43d7b39eaf44f4f6e7a1cc3ce039e64b8f29de790b0 22,decompress 0xf696a7b2463d6cd1ea2ccf4ba47a2d53cf9d9e64e8f2abe790193c7629e2a10f0dce783473befb1dee88ee8ac7732e3b61d9da86cecb9e73b29 22,decompress 0x49db164dd09266e792fa3c957da49f452445691f9748d0ee45c37225cf63aa8b1c5418def6c6a046331f318fb98bddcc581362b1db14f6189e2ac4801 23,decompress 0x24f58b2728493573c98d1e4b3ed253a29242b490cba470772321b914e7b1d0f58e108c6ed9634f53197c58c102c5f9062c67b150758a228c4c2a 22,decompress 0x4b3b1658d092bee795ba3cab7da548ad29f2e94a1dca2e8a50c3727dcf742a03a0005cfd8ee790373a6039c57dcdeaee6a13732fcb98545cbc8ec4801 23,decompress 0x25a58b2ca8496173caed1e563ed2a856951974a60ee5274528e1b940e7ba1eedd002ce7cb573c7239d945ce274e6c9e734363990adcc09ee5fcd 22,decompress 0x4c9b1663d09316e7987a3cc17da5ff452f456977974b90ee5bc372d5cf81e2940ec4206f9f0314581744c0af9a048a9021c280fa34062ee02d0ec4801 23,decompress 0x26558b3228498d73cc4d1e613ed303a297c2b4bccba5d0772e21b96ce7c0f3d6074db0376b8189b40b1fa051e50246381194c07056035eb0159b 22,decompress 0xc480131b6298ca10c5dce62b47312fb188e88c38ac61b2e30a1d98486cc1b9e60bbc303b6180ddcbfbca5fbb5 17,decompress 0x2437cf211a690592c812363fec51f4ff8f762479cbe3ba5d1d7728e766257b512b7c09554a4a9c72536a12928c946c84a09824f8712722c8ec48 22,decompress 0x24411b21fe790ad3483c96406c51f8ff8f96247acbe3c25d1db728e966257cad2b55c957e74a8cea53575292509456c4a02124f775272748eece 22,decompress 0xaf08d577f3abac955c9feae2c456f97ab64b95aee4ad2cc5666eab2a9158eceac1a655fdbaae7315680eab12e55677aaaf4554ec4aa0b0 21,decompress 0x15996aaca46562cd2af749575aaab73b5589d2ab57d55166aa0193c6469e2f9cf0b4c783253bfb11de3fceed887732f3b6971dadc8ecd9873f29 22,decompress 0x24e91b26fe7932d3497c964aec524cff9236248fcbe46a5d22f729136632854593aa0c9b7b64b023248f991ddcc88136431db20f618ffdcc7b15 22,decompress 0x24f11b273e7934d3498c964b6c5250ff92562490cbe4725d23372915663280f593908c9ad964af53247c591f20c88cf6420eb204518f902c782a 22,decompress 0x25991b2c7e795ed34adc9655ec52a6c494f97ca54ba511ff2877293f663ac501d5802eaac775281ba8301d3abee9b5774b09ba47e5d1aa2e8a47 22,decompress 0x25a11b2cbe7960d34aec96566c52aac495197ca64ba521ff28f72941663aceedd582cea8b5752723a8945d3a74e989e74a363a40add189ee8bcd 22,decompress 0x26491b31fe798ad34c3c9660ec52fcff97b624bbcbe5ca5d2df7296b6641a14a0cf9f0614582f44c16f9a0ae2105054826e1412d1a0897704287 22,decompress 0x26511b323e798cd34c4c96616c5300ff97d624bccbe5d25d2e37296d6641a3d60ced70613682e3f4163ca0acdb0506382794c1205608deb0419b 22,decompress 0x31a4698cf9cc5b4c62b25313b11883fcc3d8861b2f30a97184dc8c1d984abbc253b6128ddc93bca49bb5 16,decompress 0x4e00126feeb374c49b7344dad8a6bd47357d29a7a14cf06a677093310362400a61b51307c097d4a4bdc725d6a12e28c96ec84b4982598712c22c8f048 23,decompress 0x270809378c49b9344d9e126c54735bd29a9a14d206a68eeb3436299a81a61cad3055c97fe74bccea5d5752e25096d6c4b4212597752c2748f2ce 22,decompress 0x31200988f75c44626219a3106c587f84c3d51e1df4b0e68586c1ac3481e17a930aecf84fd1c23dbe107330780f8352ec166ee093bd890027e4b0 22,decompress 0x30bc8d8559ac2659e1174b085ab83f3bc1a9d60b2d704abe7e4193f1ba9f7310fb6c47d7843e8021f3a8cf94d07c7d23e1a11ef068f720674329 22,decompress 0x4f80127beeb3d4c49e5344f1d8a77f093b6a39d5a14e706a727a538d03666a8b3254198ef6cc20465f1f32efb996ddccb0136571db2af6194e2ac4801 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows390 : List ℕ := [decompress 0x27b1893d2689e7b14f0e12775473b3d29d7a14e906a746eb399039ca023330f599108cc6d9660f532f7c597102cb79065867b2b07595228ca42a 22,decompress 0x514012896eb440c4a1d3450cd8a85709422a3a0de9504d0a810354010376ea03b6005dad8eed103766603b257dd8eaeec21375efcbae545d6c8ec4801 23,decompress 0x28a80944f75a226250f9a286ec542f84a1351d07f4a82e8540c1aa0281bb7eeddb02ced4b5768723b3945d9274ec49e760363af0add709eeb7cd 22,decompress 0x52a012946eb498c4a4934522d8a9070947aa3a39e951ad0a8c0354590384a29424c4211f9f0894584344c20f9a0fb8507b4683a2a41c2ee0dd0ec4801 23,decompress 0x2958094a775a4e625259a291ec548784a3f51d1df4a8de854641aa2e81c253d6124db08f6b8449b4211fa101e507f2983c0ac1d18e0e5eb06d9b 22,decompress 0xc480133a0219cdd4cd98866a68333b1198e10cbd4665bd232ba1194068c9a0664bbc323b6190ddcc7bca63bb5 17,decompress 0x2704c337f6a9bb644dbcf66d1db35e119abbdcd335667fe1339a5999e326bb51357c09a54a4d1c72676a13328c996c84c8982638713122c8f448 22,decompress 0x270cc337ac89b99ecd96966c42335b7b9a86acd2fc268ed5340ed99be326bcad3555c9a7e74d0cea67575332509956c4c821263775312748f6ce 22,decompress 0x189261c47b5622b2310e7b880edc3ed2e1e8470eef7870d5c37f861af1b0c9bb862a4c2db3e14f470976f8392ec1877e0a01f043987e8b0 21,decompress 0x30c96b86246c2ccd6142cf093a58393ac18afe0acef045aa7e8193f1b51f7b20fb1da7d5a53e9309f3844f967a7c77b3e06a9effc0f778c74729 22,decompress 0x27c4c33df6a9eb644f2cf6789db3bda59db08cea35673fe13937b9c7e333e5459eaa0cf37b6770233a8f99cddcce01366f1db36f619afdccd315 22,decompress 0x27b5913d33d9e676cf0696774233b37b9d66ace9fc2746d539bc69cb30b3e0f59e908cf2d9676f533a7c59cf20ce0cf66e0eb364519a902cd02a 22,decompress 0x28a4c344b6aa216450ecf6861db429a5a1108d06dee821ab40bf0a01e33c2501e0802f02c777e81bbe301deabeef35777709bba7e5dcaa2ee247 22,decompress 0x28acc344f6aa236450fcf6869db42da5a1308d07dee829ab40ff0a03e33c2eede082cf00b577e723be945dea74ef09e776363ba0addc89eee3cd 22,decompress 0x2954c34a36aa4d64524cf6911db481a5a3d08d1cdee8d1ab463f0a2de3430c4217a8b0ba8985bf342cf3e158a50a854852e1428d1a1397709a87 22,decompress 0x295cc34a76aa4f64525cf6919db485a5a3f08d1ddee8d9ab467f0a2fe34309b617a6d0b87e85a7942cdae159eb0a86385394c2805613deb0999b 22,decompress 0x33b3099cda8cdd9066b3d33276998694cbc2265b7b32a6a994fc0c9f8c4bfbc25db612dddc963ca4afb5 16,decompress 0x540e2e9f4934f0f9a750f538b029b7114d2a7a64e3530d3e972ef4b14362400a75b513a7c09cd4a4e5c72716a13828c9bec84dc9826d8713622c8f848 23,decompress 0x2a0f174fe49a7a7cd3b87a9cd814df88a6b53d3371a98e9f4bd77a5aa1a75cad3a55c9cfe74e4cea71575382509bd6c4dc2126d775362748face 22,decompress 0x189002b478b5a124acf3e56743cb36c0599c42cba9d6538cb274f590bbac750d079ba83aa441bb3a0cf4505f6e829cc41203a084b9039de818b0 22,decompress 0x10796a83a4641acd20c2cd05ba482ad54139da084e903abe8181940bc5a04925019f280a1e40360200e20ffd4e7f9c63fba79fc5dcfda8674b29 22,decompress 0x556e2eaa493548f9aa10f54eb02a671152aa7a90e3546d3ea22ef50943692a8b48541a3ef6d1a0468b1f344fb9a1ddcd08136831db40f619fe2ac4801 23,decompress 0x2abf1755649aa67cd5187aa7d8153788a9753d4971aa3e9f51577a86a1b490f5a4108d1ed968cf53457c5a2102d0f9068467b41075a0228cfc2a 22,decompress 0x56ce2eb54935a0f9acd0f564b02b1711582a7abce355cd3ead2ef5614379aa03cc005e5d8ef2903792603c857de3eaef1a1378afcbc4545e1c8ec4801 23,decompress 0x2b6f175ae49ad27cd6787ab2d8158f88ac353d5f71aaee9f56d77ab2a1bcdeede602cf2cb5794723c9945e4274f1c9e78c363c50ade209ef0fcd 22,decompress 0x582e2ec04935f8f9af90f57ab02bc7115daa7ae8e3572d3eb82ef5b9438778843a14a1cf9f0e14586f44c36f9a1a8a90d1c2867a34322ee18d0ec4801 23,decompress 0x2c1f1760649afe7cd7d87abdd815e788aef53d7571ab9e9f5c577adea1c3b9b61d1eb0e76b8709b4371fa1b1e50d46386994c33056195eb0c59b 22,decompress 0xc480135bc59ac924d59f26aa1e353601a8e20d3d4e699c634ba79a45dcd1a8668bbc343b61a0ddccfbca67bb5 17,decompress 0x2a02714fb4ca797953a1029c7054d986a691d532426985774bbc9a58fb27fb513f7c09f54a4f9c727b6a13d28c9e6c84f0982778713b22c8fc48 22,decompress 0x2a0a714ff4ca7b7953b1029cf054dd86a6b1d53342698d774bfc9a5afb27fcad3f55c9f7e74f8cea7b5753d2509e56c4f0212777753b2748fece 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows420 : List ℕ := [decompress 0xb45385a1a62cfbc967080b3782598c32cb8e965212b26bb591e4ac77d9631bab16a4589b3ac3f456176eb05cc58003abf4b95f1deaf4b0 21,decompress 0x16316ab1646588cd2c32cd613a4b06d55819dabf4e95f2beaf41940a9c204d3101de480840403c1200618ffc747f9093fb5d9fcf24fdbec74f29 22,decompress 0x2ab2715534caa579550102a770553186a951d548426a3577513c9a84fb354545a9aa0d4b7b6a3023508f9a7ddcd381369b1db4cf61a5fdcd2b15 22,decompress 0x2aba715574caa779551102a7f0553586a971d549426a3d77517c9a86fb3540f5a9908d4ad96a2f53507c5a7f20d38cf69a0eb4c451a5902d282a 22,decompress 0x2b62715ab4cad179566102b270558986ac11d55e426ae57756bc9ab0fb3d8501eb802f5ac77aa81bd4301e9abef4b577a309bd07e5e7aa2f3a47 22,decompress 0x2b6a715af4cad379567102b2f0558d86ac31d55f426aed7756fc9ab2fb3d8eedeb82cf58b57aa723d4945e9a74f489e7a2363d00ade789ef3bcd 22,decompress 0x2c12716034cafd7957c102bd7055e186aed1d574426b95775c3c9adcfb44614a22e2111289887f344215220a8b103cf87ee143ed1a1e9770f287 22,decompress 0x2c1a716074caff7957d102bdf055e586aef1d575426b9d775c7c9adefb4463d622cdb1107e8867944218e20a6d1036b87f94c3e0561edeb0f19b 22,decompress 0x35a9c1acd30d5de46a840353c11a8618d3c746990934b5d9a4f24d1bec4d3bc267b6132ddc98bca4c3b5 16,decompress 0x59863acb2ef65089b241159031ec73eb6300bb1521d8804ec35b56109062400a89b51447c0a1d4a50dc72856a14228ca0ec8504982818714022c90048 23,decompress 0x2ccb1d65d77b2a44d9308ac898f63df5b1a05d8b90ec482761edab0a48289cad4455ca1fe750ccea8557542250a0d6c5042128177540274902ce 22,decompress 0x189002b998e5cabbae422571844b89f55c321ae004d6f920b62da5ac63ad302d121ba88ea4445b3a21edd1039887fd143c03a1d4b90e1de86cb0 22,decompress 0x11216a88e46444cd221749105aa87cb343d9da1d4e90e2be86c19434c72195dd0c11285cc742c112157d50a01684e4342409a11b690812075329 22,decompress 0x37f639beaeedec896f21137731dbabeadca436e009b6e02db6db4dac906bea8b5e541aeef6d72046b71f35afb9acddcd60136af1db56f61aae2ac4801 23,decompress 0x1c031cdf9776f844b7a089bc18edd9f56e805b7390db8826dbeda6d84835f0f5af108d76d96b8f535b7c5ad102d67906b067b57075ab228d542a 22,decompress 0x5ae63ad62ef6a889b50115a631ed23eb6880bb4121d9e04ece5b5668907c6a03e2005f0d8ef81037be603de57deeeaef72137b6fcbda545ecc8ec4801 23,decompress 0x2d7b1d6b577b5644da908ad398f695f5b4605da190ecf827676dab36483e3eedf102cf84b57c0723df945ef274f749e7b8363db0aded09ef67cd 22,decompress 0x5c463ae12ef70089b7a63dbb7d6dc8176dc22b6d21db404ed95b56c0908a229450c4227f9f13a8989bf344c516258a9129c2893a34482ee23d0ec4801 23,decompress 0x2e2b1d70d77b8244dbf08adf18f6f1f5b7405db890eda8276cedab62484513d6284db13f6b89c3f44d3ca2626d12c6389594c49056245eb11d9b 22,decompress 0xc480137ac71bc5dcdd9126e822372639b87d4db8166da4336a099b4b68d99206cbbc363b61b0ddcd7bca6bbb5 17,decompress 0x2cc4c76587cb28fe59295ac863f638bdb193dd8a05ac458361beeb09b6a93b51497c0a454a521c728f6a14728ca36c85189828b8714522c90448 22,decompress 0x2cccc765c7cb2afe59395ac8e3f63cbdb1b3dd8b05ac4d8361feeb0bb6a93cad4955ca47e7520cea8f57547250a356c5182128b77545274906ce 22,decompress 0xb9a635ca3e2e47f171cacb88bd5c20b2e0b056fedab7aa45bbb3adcf456df6eb69cc5b203ad8fb96ba5cb5b1f5aa6ead43bd69cf6b48b0 21,decompress 0x16f48cb759a5b859adb7496d5aab673b5ae9d2d52d56a2beb481943531a191f10c3f885f1f42d2b2152f50a4f684c1642560a11fb9086da75729 22,decompress 0x1bfcc6df47c6f6fe379959bbe3edd4bd6e40b370b05b74f6db7ee6d7b6b6a545b4aa0da37b6cf023668f9b2ddcd90136c71db62f61b0fdcd8315 22,decompress 0x1c04c6df87c6f8fe37a959bc63edd8bd6e93db73059b8d82dbfee6d9b6b6a0f5b4908da2d96cef53667c5b2f20d90cf6c60eb62451b0902d802a 22,decompress 0x2d74c76b07cb54fe5a895ad363f690bdb453dda005acf583673eeb35b6bee501f6802fb2c77d681bea301f4abefa3577cf09be67e5f2aa2f9247 22,decompress 0x2d7cc76b47cb56fe5a995ad3e3f694bdb473dda105acfd83677eeb37b6beeeedf682cfb0b57d6723ea945f4a74fa09e7ce363e60adf289ef93cd 22,decompress 0x2e24c77087cb80fe5bdc7edd97b6e67bb6f2b5b605ada5836cbeeb61b6c5cc422da8b16a898b3f3458f3e2b8a5158548aae1454d1a2997714a87 22,decompress 0x2e2cc770c7cb82fe5bf95adf63f6f0bdb753ddb805adad836cfeeb63b6c5c9b62da6d1687e8b279458dae2b9eb158638ab94c5405629deb1499b 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows450 : List ℕ := [decompress 0x37b319bc1f0ddbf86ea563738f9b82f4dbcf66d81636b609b4fb8d9eda4e7bc271b6137ddc9b3ca4d7b5 16,decompress 0x3120058844ec3843619d830af018401cc1906608503024d5804aabf8245f9e7a9db514e7c0a6d4a535c72996a14c28ca5ec852c982958714a22c90848 23,decompress 0x188c4ec3c4361bd830bf018481cc1d0660a503034d580caabfc245fbe7a9dcad4e55ca6fe7534cea995754c250a5d6c52c212957754a27490ace 22,decompress 0x189002bee275f421af9ec17c780bdd065ec502f54d57a4aabcc245e5e7af10391c9ba8e2a446fb3a36f451af6e8d1cc46603a324b9189de8c0b0 22,decompress 0x11c96a8e24646ecd2362cd1aba48d2d54679da324e918abe8c01945f13a2eec11681c8b3c04568322a28114a6a8a04344f2aa2609112f9e75b29 22,decompress 0x5da89eec08775bb0ba9e05d203ae820d738a0b989adca956e404971bcf716a8b8a541c4ef6e220470f1f386fb9c2ddce10137071db82f61c0e2ac4801 23,decompress 0x2edc4f76443bafd85d5f02e981d74506b9e505cd4d6e5cab72424b8fe7b8b0f5c5108e26d9710f53877c5c3102e179070867b83075c1228e042a 22,decompress 0x5f089ef70877b3b0bd5e05e803af320d790a0bc49ade0956ef049773cf7f2a03f8005fbd8efd9037ea603f457df9eaefca137e2fcbf0545f7c8ec4801 23,decompress 0x2f8c4f7bc43bdbd85ebf02f481d79d06bca505e34d6f0cab77c24bbbe7bf9eedfc02cfdcb57ec723f5945fa274fcc9e7e4363f10adf809efbfcd 22,decompress 0x60689f0208780bb0c01e05fe03afe20d7e8a0bf09adf6956fa0497cbcf8ce29466c4232f9f192898c7f3462516308a9181c28bfa345e2ee2ed0ec4801 23,decompress 0x303c4f81443c07d8601f02ff81d7f506bf6505f94d6fbcab7d424be7e7c673d6334db1976b8c83f4633ca3126d184638c194c5f0562f5eb1759b 22,decompress 0xc480139b139cc10ce5f6072bc0392071c8418e39407193538b2a9c4090e1f9e70bbc383b61c0ddcdfbca6fbb5 17,decompress 0x1882a2c3ada61944b0ad7184280c190e60889302cf580658bf8c55f8802a7b51537c0a954a549c72a36a15128ca86c85409829f8714f22c90c48 22,decompress 0x188aa2c3eda61b44b0bd7184a80c1d0e60a89303cf580e58bfcc55fa802a7cad5355ca97e7548ceaa357551250a856c5402129f7754f27490ece 22,decompress 0xbed515f56d2f9a257c6b8bdd0e5ec892f5cf57a658bccc55e4802f1501781babbea45ddb3aedf457676ebadcc5d403ae94b9741deb9cb0 21,decompress 0x17816abbe465dccd2ed2cd763a4baed55d59dae94e9742beb9c1945ea8a2ea2516a808b35c4568722a44914e7a8a2da44f9622631512a0075f29 22,decompress 0x2ed2a3762dabad44dd4d72e92817410eb9c895cccf6e5659720c5b8c80396545caaa0e537b727023928f9c8ddce401371f1db8ef61c6fdce3315 22,decompress 0x2edaa3766dabaf44dd5d72e9a817450eb9e895cdcf6e5e59724c5b8e803960f5ca908e52d9726f53927c5c8f20e40cf71e0eb8e451c6902e302a 22,decompress 0x2f82a37badabd944dead72f42817990ebc8895e2cf6f0659778c5bb8804045020180300ac780281c00301ffabeffb577fb09bfc7e5fdaa2fea47 22,decompress 0x2f8aa37bedabdb44debd72f4a8179d0ebca895e3cf6f0e5977cc5bba80404eee0182d008b580272400945ffa74ff89e7fa363fc0adfd89efebcd 22,decompress 0x3032a3812dac0544e00d72ff2817f10ebf4895f8cf6fb6597d0c5be480472c4238a8b1c2898dff346ef3e368a51b0548d6e146ad1a349771a287 22,decompress 0x303aa3816dac0744e01d72ffa817f50ebf6895f9cf6fbe597d4c5be6804729b638a6d1c07e8de7946edae369eb1b0638d794c6a05634deb1a19b 22,decompress 0x39aa89ccb68e5d1272b5c392a01c8438e3a2471b3d38b961c4314e1a004fbbc27bb613cddc9dbca4ebb5 16,decompress 0xc4801221f390f19087202437ae2196a10bf8085294424d3211c71076a08328c416c8208981038708122c40448 17,decompress 0x2199590bab8857ce4219d20eae9064a082ad841042206ee9024e880d9c403e71fe320fe34c7ea023f3ae 16,decompress 0x62400925f9c920c848cd324480921eb8901ba47ea423db391df448e76e46dcc234039194b88c1de45cb0 16,decompress 0x2405a91f9188f334474b3238e911bb548d6764653a230af9170648b7ce45464228699134048975c44729 16,decompress 0xc48012bbf395c190ad9a6569012b3d7158544abaa055b7b2ab02154fb8a9ddc548132a31d9508f8a7fb053b15 17,decompress 0x2b01e957210ab5b2555ea2a840953e40a919e5441d2a0f894f450a705450fe72843214134ca02024ffae 16,decompress 0xc48012dbf396c190b59a65a9012d3d7168004b3d8e599032ca6016457cb1eae58a132c2a01607e4afaa257a47 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows480 : List ℕ := [decompress 0x2d00b1672d4b31c8596512c89d163278b10d8587bb2c01595f13caf79a523e728e3214634ca2a02513ae 16,decompress 0xc48012fbf397c190bd9a65ebae2f229178c40bbf9e5d9012eaa2974a24b9fcc5c8542e2e1170d18b79765ba87 17,decompress 0x2f27a9789b4bbed65d5362e83f1733c8b90c65c7292e00a96fbd4b7336537e72983214b34ca5202527ae 16,decompress 0x3120047dfce3e8641f2698f84047bf5c3dbbc1ebb60f4ddc79bca3cbb5 11,decompress 0x4cb0064332b2112d905ab481caa3ff111f5d48f7d7c79aea3bc171d5948e648a4d6912636692e45494702497592433691d7e48ce6245399225bc8e8fd 23,decompress 0x24465521d9590a96c83d5a407111f9d48f9d7c7aaea3c4171d9948e848a4d6392618292ce3495f5249239247de91d4048dcda4508d2216e8ea15 22,decompress 0x265802af32a576caabad595cba8ae3af56f5d2b682d5ab28ad09156096aa9e20f69da7b3703d6499ea76cf4c107a3083cff81e6d80f2a1479087 22,decompress 0xf6be87b1183d74a1eae28f499c7a2353ce0d1e698cf2a107929b3c7951e2654f0a5a783563bfc41de750eef5e772ba3b7059da650ec92273b7a 22,decompress 0x4cb0064ee5526d9593296c97d5a4af1124dd4923d7c8faea46c1722d9491248b1d9318e006c6fcf6343eb190d98c316c5f2d62c243159cd8a040c4e7c 23,decompress 0x24f6552719593496c98d5a4b711251d4925d7c90aea474172319491448b1d5158e67cc6ec2635ebb19a598c150c5dd862d1e315d498a47ec4c07 22,decompress 0x4cb00659e552c59595e96cadd5a55f112a7af94f5d4a582e513a92859493e48ba1175d05e2e7cf773c4eb9d0adce664e6e16734753997f5cc73ce5de6 23,decompress 0x25a6552c99596096caed5a567112abaf9515d4a682e523a928d9494048ba1f6dd034ce7e0573c4939d12dce71ce6eb97343a39960dcc5eee5ec5 22,decompress 0x4cb00664e5531d9598a96cc3d5a60f112fdd497bd7cbbaea5cc172dd9496a48c0f6560730d0367f8195640b5de0571502579811a0c07846033c10153e 23,decompress 0x2656553219598c96cc4d5a61711301d497dd7cbcaea5d4172e19496c48c0fc9207435035078195dc0b1e6051f102478811afc0793a03655016d6 22,decompress 0x132c0131b9518c654c5a5a62b56313c4188750c3f5e61aba30b05984650c1922609cd302bd180a9cbfde25faeb 17,decompress 0x2432932131d9059bc81e8e3f8611f6488f673c79d723b9251d4138e6faa576912b366956454a87025366d293ac9457e4a0e624f399275bc8ecfd 22,decompress 0x24474721d4990b8ec83cde400611fa488f873c7ad723c1251d8138e8faa576392b182954e34a9f5253fbd2911c945404a1cda4f08d2716e8ee15 22,decompress 0xaf3a3576a4abacdd5cc90ae0e756fae2b62495a826ad1f556676ab2dc158926ac31d55f042aec2156fe0ab360556852aa76d54860aa087 21,decompress 0x159be8ac9185634a2af3395746aab41a55931aab42155714aa29b3c7d19e2524f0e3a783373be181de920ee9ce7735c3b6491da04cecbea73f7a 22,decompress 0x24ef4726d499338ec97cde4a86124e4892273c8fd724692522c13912fab2893193806c9bcf64a3eb240d991e5ac884864339b200818fb16c7a7c 22,decompress 0x24f747271499358ec98cde4b0612524892473c90d724712523013914fab2851593e7cc9ac264bebb24a5991bb0c8a3c643a93208fd8f950c7807 22,decompress 0x259f472c54995f8ecadcde558612a4e794fae4a524a514912841393efabac175d5de2ea8f77524eba80add3e64e9a1674a753a47f5d1f3ce89e6 22,decompress 0x25a7472c9499618ecaecde560612a8e7951ae4a624a5249128c13940fabacf6dd5b4ceaa05752493a812dd3f1ce9ab974a3a3a460dd1deee8ac5 22,decompress 0x264f4731d4998b8ecc3cde608612fe4897a73cbbd725c9252dc1396afac1a6560ccff062ac82ebbc16e2a0ab0d05179827a0c1284608bc10413e 22,decompress 0x2657473214998d8ecc4cde610613024897c73cbcd725d1252e01396cfac1ac920ca0f062bb82e3cc163e20ac3505078827afc1293a08e55042d6 22,decompress 0x31bd198c524c5e3a62b3731218188920c39ce61b5c30a4918404cc1bea4a9cd252bd128a9c93de249aeb 16,decompress 0x4e06526f915377689b67c4dac366bbb1357659a7e2ccfa66676033317c99600a616913036697e454bc7025d66d2e3ac96d7e4b4e62593992c5bc8f0fd 23,decompress 0x270b2937b689b87c4d9c066c3b135b659a9e2cd2a66689153430d99abe2616393018297ce34bdf525dfbd2e11c96d404b5cda5908d2c16e8f215 22,decompress 0x31232988c8ac45b46213e31061b87f01c3cec61dd970e78b86e99c34be617dc30a92784ddbc2304610c2307fe183760c1676e0942a658027e487 22,decompress 0x30ba3185694c27c561133b0846b83c1ac1b31e0b7d304a107e69b3f0451f7da0fb61a7d7013e8ca1f3760f91f07c7653e1e29efa64f72f87437a 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows510 : List ℕ := [decompress 0x4f86527b9153d7689e47c4f1c3677e033b5d89d5e2ce7a66726cb38d7c99600b3393199006cc7cf6603eb2f0d997316cb72d6582432b9cd95040ca67c 23,decompress 0x27b6d13d0f89e786cf0c06773b13b3659d7e2ce9a66741153997c9caca3335159967ccc6c2661ebb2fa5997150cb5d86591e32bd499547eca407 22,decompress 0x5146528911544368a1c7c50cc3685603421d8a0db2d04f16815334017c99600bb7175db5e2ed4f77684ebb30add9664ec616760753af7f5d773ceb5e6 23,decompress 0x28ab2944c8aa23b450f3e286e1b42f01a12ec507d9682f8b40e99a02be3b7f6ddb34ced605768493b312dd971cec6b97603a3af60dd75eeeb6c5 22,decompress 0x52a6529411549b68a487c522c3690603479d8a39b2d1af168c5334597c99600c256561230d08e7f845564215de1071507f4183d08c1d5e60e3c106d3e 23,decompress 0x295b294a48aa4fb45253e291e1b48701a3eec51dd968df8b46699a2ebe425c921243508d078455dc211e6101f107f5f83d2741d1e20e65506ed6 22,decompress 0x132c0133aca19c228cded0668f833386998c04cbbb065b6532be2994a64c9af8649cd322bd190a9cc7de263aeb 17,decompress 0x27079337dec9baa34db7ae6d50d35f989aacdcd392267ec733bc499954a6b691353669a6454d07026766d333ac9957e4c8e6263399315bc8f4fd 22,decompress 0x270f93379469b8f5cd9f126c7313599b9a9244d2d8e68bd93428699b54a6b639351829a4e34d1f5267fbd3311c995404c9cda6308d3116e8f615 22,decompress 0x1893c9c46f662251b10bd788286c3fe261ee630eb3787248c37b1e1aaa70c9db86370c2c49e1476f0941183b60c188560afc3046107e887 21,decompress 0x30cbe986118c2d4a614e2b0919d83a63c188460a06b0446a7ea9b3f0f61f7518fb50c7d7c43e9e49f3e60f93d67c59b3e1241efd8cf75527477a 22,decompress 0x27c7933ddec9eaa34f27ae78d0d3bfc49dbcc4ea92273ec73919b9c754b3e9319e806cf3cf6763eb3a0d99ce5ace04866f39b360819ab16cd27c 22,decompress 0x27b28d3d1eb9e7434f0f12777313b19b9d7244e9d8e743d939aa99cbe4b3e5159ee7ccf2c2677ebb3aa599cbb0ce23c66fa93368fd9a950cd007 22,decompress 0x28a793449eca20a350e7ae8650d42bc4a11cc50666e8249140b63a0154bc2175e0de2f00f777e4ebbe0addee64ef216776753ba7f5dcf3cee1e6 22,decompress 0x28af9344deca22a350f7ae86d0d42fc4a13cc50766e82c9140f63a0354bc2f6de0b4cf020577e493be12ddef1cef2b97763a3ba60ddcdeeee2c5 22,decompress 0x2957934a1eca4ca35247ae9150d483c4a3dcc51c66e8d49146363a2d54c3061a17d590b97785bc542c9fe15b2b0a979853a0c2884613bc10993e 22,decompress 0x295f934a5eca4ea35257ae91d0d487c4a3fcc51d66e8dc9146763a2f54c3086a17d770b87985a7c42c41e15e490a878853afc2893a13e5509ad6 22,decompress 0x33be499c7b0cda8c669eb33343198f10cbf306599b32b24194d8cc9d524bdcd25cbd12da9c965e24aeeb 16,decompress 0x5408c29f1134f2b3a75e2d386369b02b4d08ba6453d30d32973314b15899600a756913a3669ce454e47027166d383ac9bd7e4dce626d399365bc8f8fd 23,decompress 0x2a0c614fc89a7b59d3bf169cb1b4dc15a6a45d3329e98e994bd98a5aac2756393a1829cce34e5f5271fbd3811c9bd404ddcda6d08d3616e8fa15 22,decompress 0x265802b46305a044acfacd6778ab358d5980aacb22d6514eb274c590cc2c7561079da83b7041a49a0c76d05c1082b08413f8208d8103a1481887 22,decompress 0x107be88391841b4a20ce290599c82a354120d20898d03a1081a9b40b1820422501d6680bc5402c6a00054ff9167f8a73fba61fc660fdab074b7a 22,decompress 0x5568c2aa11354ab3aa1e2d4e636a602b5288ba9053d46d32a23315095899600b49931a4006d1fcf68c3eb450d9a2316d0f2d684243419cda0040cfe7c 23,decompress 0x2abc6155489aa759d51f16a7b1b53415a9645d4929ea3e9951598a86ac349515a467cd1ec268debb45a59a2150d0dd86851e341d49a047ecfc07 22,decompress 0x56c8c2b51135a2b3acde2d64636b102b5808babc53d5cd32ad3315615899600bcd175e65e2f2cf77944ebc90ade4664f1e1678c753c57f5e273cf0de6 23,decompress 0x2b6c615ac89ad359d67f16b2b1b58c15ac245d5f29eaee9956d98ab2ac3cdf6de634cf2e05794493c912de471cf1eb978c3a3c560de25eef0ec5 22,decompress 0x5828c2c01135fab3af9e2d7a636bc02b5d88bae853d72d32b83315b95899600c3b61a1d32b0e67f871564375de1b7150d579869a0c33846193c10c53e 23,decompress 0x2c1c6160489aff59d7df16bdb1b5e415aee45d7529eb9e995c598adeac43b86a1d6490e5078715dc371e61b1f10d478869afc3393a196550c6d6 22,decompress 0x132c0135b181ac224d5d666abc5352c69a8054d3916698a734ba61a4660d1ab0689cd342bd1a0a9ccfde267aeb 17,decompress 0x2a00ff4fb49a783bd3ae2e9c4074dba3a68c9532c8a986014b8efa591ca7f6913f3669f6454f87027b66d3d3ac9e57e4f0e62773993b5bc8fcfd 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows540 : List ℕ := [decompress 0x2a08ff4ff49a7a3bd3be2e9cc074dfa3a6ac9533c8a98e014bcefa5b1ca7f6393f1829f4e34f9f527bfbd3d11c9e5404f1cda7708d3b16e8fe15 22,decompress 0xb447f5a1a4acf1dd67716b3603599d1acb64965644b270059077ac78e5631dab177058849ac376d61410b0708581f82bfd815f214af487 21,decompress 0x1633e8b15185894a2c3e296119cb06355800d2bf98d5f210af69b40a3fa04d25018ee80b8b40301a00e8cffb247fb223fb801fc3bcfdc7274f7a 22,decompress 0x2ab0ff55349aa43bd50e2ea7407533a3a94c9548c8aa3601510efa851cb54931a9806d4bcf6a23eb500d9a7e5ad384869b39b4c081a5b16d2a7c 22,decompress 0x2ab8ff55749aa63bd51e2ea7c07537a3a96c9549c8aa3e01514efa871cb54515a9e7cd4ac26a3ebb50a59a7bb0d3a3c69ba934c8fda5950d2807 22,decompress 0x2b60ff5ab49ad03bd66e2eb240758ba3ac0c955ec8aae601568efab11cbd8175ebde2f58f77aa4ebd40ade9e64f4a167a2753d07f5e7f3cf39e6 22,decompress 0x2b68ff5af49ad23bd67e2eb2c0758fa3ac2c955fc8aaee0156cefab31cbd8f6debb4cf5a057aa493d412de9f1cf4ab97a23a3d060de7deef3ac5 22,decompress 0x2c10ff60349afc3bd7ce2ebd4075e3a3aecc9574c8ab96015c0efadd1cc4665622b0d11177887c54425e620d591027f87fa0c3e8461ebc10f13e 22,decompress 0x2c18ff60749afe3bd7de2ebdc075e7a3aeec9575c8ab9e015c4efadf1cc46c9222c35110798867c4421e220d771010787fafc3e93a1ee550f2d6 22,decompress 0x35a3f9acd24d58ee6ab8b353019a8e8cd3b2469b2234b801a43bcd1c724d1cd266bd132a9c98de24c2eb 16,decompress 0x598a26cb333651eab2485590a92c75b96309bb1404d886b6c34db6104c99600a8969144366a1e4550c7028566d423aca0d7e504e6281399405bc900fd 23,decompress 0x2ccd1365d99b2af559342ac8d4963edcb1a4dd8b026c4b5b61e6db0a2628963944182a1ce350df5285fbd4211ca0d40505cda8108d4016e90215 22,decompress 0x265802b9a895caccae47a971a14b8adc5c204ae06b56f898b626d5ad522d326d121da88f7044449a218211061087ddb43df821dd810e21486c87 22,decompress 0x1123e888d184454a2213391046a87f8a43c0d21d98d0e21086e9b43544a196650c3d485ea442c85215b710a13684c09424d6a119b5080987537a 22,decompress 0x4cb005bfd12df5996f6f5379429bbd48dd6dc6e404b706b5b7136db66d6d62635f931af006d77cf6b83eb5b0d9ad316d672d6b0243579cdab040d567c 23,decompress 0x1c0512df9996f8f537a429bc548ddadc6e84db73025b8b5adbe6d6d82635f515af67cd76c26b9ebb5ba59ad150d65d86b11e357d49ab47ed5407 22,decompress 0x5aea26d63336a9eab50855a6a92d25b96889bb4004d9e6b6ce4db6684c99600be3175f15e2f84f77c04ebdf0adef664f76167b8753db7f5ed73cf65e6 23,decompress 0x2d7d136b599b56f55a942ad3d49696dcb464dda1026cfb5b6766db36263e3f6df134cf86057c0493df12def71cf76b97b83a3db60ded5eef66c5 22,decompress 0x5c4a26e1333701eab7b525bbb72dc9376dd0ab6c04db46b6d94db6c04c99600c516562830d13e7f89cbbc4de2a2655912d79895a0c49846243c111d3e 23,decompress 0x2e2d1370d99b82f55bf42adf5496f2dcb744ddb8026dab5b6ce6db6226451c922843513d0789c3cc4d3e22657712c78895afc4993a2465511ed6 22,decompress 0x132c0137b449bc664ddbd46e90a373521b8b70db9366d80936ad69b49b4d98986c9cd362bd1b0a9cd7de26baeb 17,decompress 0x2cc2d165997b294e59238ec81f563b40b198858a7c6c418f61a30b092da9369149366a46455207028f66d473aca357e518e628b399455bc904fd 22,decompress 0x2ccad165d97b2b4e59338ec89f563f40b1b8858b7c6c498f61e30b0b2da9363949182a44e3521f528ffbd4711ca3540519cda8b08d4516e90615 22,decompress 0xb99685cacbae4a71719c6b8b405c2f8ae031d6fcb6b7b705ba49adc76d6dc10b6b085b3f82d88c16bec0b58fa5aa76ad442969e20b4887 21,decompress 0x16f230b76945b9c52db3396d46ab641a5af31ad57d16a210b4a9b434b421965d0c53885cfa42c71a15d010a62084df142463a118c1084b67577a 22,decompress 0x1bfad0df5976f74e37938dbb9f4dd7406e4f8b7031db7620db6306d72db6a931b4806da3cf6ce3eb660d9b2e5ad90486c739b62081b0b16d827c 22,decompress 0x1c02d0df9976f94e37a38dbc1f4ddb406e9883737c5b898edbe306d92db6a515b4e7cda2c26cfebb66a59b2bb0d923c6c7a93628fdb0950d8007 22,decompress 0x2d72d16b197b554e5a838ed31f569340b45885a07c6cf18f67230b352dbee175f6de2fb0f77d64ebea0adf4e64fa2167ce753e67f5f2f3cf91e6 22,decompress 0x2d7ad16b597b574e5a938ed39f569740b47885a17c6cf98f67630b372dbeef6df6b4cfb2057d6493ea12df4f1cfa2b97ce3a3e660df2deef92c5 22,decompress 0x2e22d170997b814e5bd3eadde816e710b6e71db67c6da18f6ca30b612dc5c61a2dd59169778b3c54589fe2bb2b159798aba0c5484629bc11493e 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows570 : List ℕ := [decompress 0x2e2ad170d97b834e5bf38edf1f56f340b75885b87c6da98f6ce30b632dc5c86a2dd77168798b27c45841e2be49158788abafc5493a29e5514ad6 22,decompress 0x37ab41bc65cddd386e8e33727d1b8d00dbe206d9f136a639b48c0d9cb64e5cd270bd137a9c9b5e24d6eb 16,decompress 0x4cb0058837cc3be6618d430ae71841dec1b746093f30247d80004bfb495f9b7a9d6914e366a6e455347029966d4c3aca5d7e52ce62953994a5bc908fd 23,decompress 0x188b7cc3fe661ad430be71849dec1f7460b3f30347d80804bff495fbb7a9d6394e182a6ce3535f5299fbd4c11ca5d4052dcda9508d4a16e90a15 22,decompress 0x265802bedbe5f5f32f96a17c738bdf745ed3f2f547d7a004bcf495e5b7af13bd1c9da8e37046e49a3676d1ac108d308467f8232d8118a148c087 22,decompress 0x11cbe88e11846f4a236e291a99c8d2354660d23298d18a108c29b45edf22e6a1169de8b39c457ba22a9f914a3e8a3e644e01226d2512ede75b7a 22,decompress 0x5da6faec7cd759a8ba9ce5d23bee86e973a7eb988fdca00ae469371b6f99600b8b931c5006e27cf7103eb870d9c3316e172d708243839cdc1040e067c 23,decompress 0x2edb7d767e6baed45d5e72e99df74774b9f3f5cd47ee580572749b8fb7b8b515c567ce26c2711ebb87a59c3150e15d87091e383d49c147ee0407 22,decompress 0x5f06faf77cd7b1a8bd5ce5e83bef36e97927ebc48fde000aef6937736f99600bf9175fc5e2fdcf77ec4ebf50adfa664fce167e4753f17f5f873cfbde6 23,decompress 0x2f8b7d7bfe6bdad45ebe72f49df79f74bcb3f5e347ef080577f49bbbb7bf9f6dfc34cfde057ec493f512dfa71cfceb97e43a3f160df85eefbec5 22,decompress 0x6066fb027cd809a8c01ce5fe3befe6e97ea7ebf08fdf600afa6937cb6f99600c676563330d1967f8c8bbc63e2a31559185798c1a0c5f8462f3c11753e 23,decompress 0x303b7d817e6c06d4601e72ff9df7f774bf73f5f947efb8057d749be7b7c67c9233435195078c83cc633e231577184788c1afc5f93a2f655176d6 22,decompress 0x132c0139adf1ccf98e5b5072b9c392779c8dd0e3cfc7191f38a011c4d24e1ede709cd382bd1c0a9cdfde26faeb 17,decompress 0x1881c6c395b6198e30a11d84464c1908609ca302dc58011ebf9aa5f8fc2a769153366a9645548702a366d513aca857e540e629f3994f5bc90cfd 22,decompress 0x1889c6c3d5b61b8e30b11d84c64c1d0860bca303dc58091ebfdaa5fafc2a763953182a94e3549f52a3fbd5111ca8540541cda9f08d4f16e90e15 22,decompress 0xbece35f4adaf9c717c08ebdd085edca2f5dc57a11ebcdaa5e4fc2f18c9781dabbf705dc49aed76d76410baf085d5f82e9d8174214b9c87 21,decompress 0x1783e8bbd185dd4a2ede297619cbae355d40d2e998d74210b9e9b45e71a2ec7116c648b0474568422ae5114ee28a15b44e47a266a912bf075f7a 22,decompress 0x2ed1c77615bbad8e5d411ee946574108b9dca5ccdc6e511f721aab8cfc396931ca806e53cf7263eb920d9c8e5ae404871f39b8e081c6b16e327c 22,decompress 0x2ed9c77655bbaf8e5d511ee9c6574508b9fca5cddc6e591f725aab8efc396515cae7ce52c2727ebb92a59c8bb0e423c71fa938e8fdc6950e3007 22,decompress 0x2f81c77b95bbd98e5ea11ef446579908bc9ca5e2dc6f011f779aabb8fc40417601de3008f78024ec000adffe64ffa167fa753fc7f5fdf3cfe9e6 22,decompress 0x2f89c77bd5bbdb8e5eb11ef4c6579d08bcbca5e3dc6f091f77daabbafc404f6e01b4d00a058024940012dfff1cffab97fa3a3fc60dfddeefeac5 22,decompress 0x3031c78115bc058e60011eff4657f108bf5ca5f8dc6fb11f7d1aabe4fc47261a38d591c1778dfc546e9fe36b2b1b1798d7a0c6a84634bc11a13e 22,decompress 0x3039c78155bc078e60111effc657f508bf7ca5f9dc6fb91f7d5aabe6fc47286a38d771c0798de7c46e41e36e491b0788d7afc6a93a34e551a2d6 22,decompress 0x39a719cc56ce5e3872847393191c8420e3f2871b7138a479c46a8e1bf04f9cd27abd13ca9c9dde24eaeb 16,decompress 0x132c012203590f21c875c44348d218d210b6cc8548a4271e2107010766c833ac4157e208e6103398815bc404fd 17,decompress 0x218c710b304851c6423ea20ff790623882a804139b206119022dc80c2a4006b1fe438fec787edc43f08d 16,decompress 0x996009251ac9210e48f1e24571121234901da47f7023c4991d76c8e41046f08235f8119d808c21445c87 16,decompress 0x240fa11f4608f5284778a2386711b8d48d0344666323084117a6c8b0d6454872298f113b888911a4477a 16,decompress 0x132c012ba3595c21cade3c56ae22b246958930ab80655bcf2aa3e95462ca9e5a548482a3399500d8a784053a7c 17,decompress 0x2b0a2957cf8ab584557d72a854153760a9478547522a14b14f8fca700e50c6b28443941c78a05c44fc8d 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows600 : List ℕ := [decompress 0x132c012da3596c21cb5e3c5aae22d246968bc4b39ee5989d2ca15964cc8b1c2c588ea2c22e9607f4aff3c579e6 17,decompress 0x2d0d3167814b31245944b2c9c7163ae4b10e8587db2c0c195fbdcaf58a5206b28e43946c78a2dc45108d 16,decompress 0x132c012fa3597c21cbde3c5e88d2f2ca978618bbcfe5dae22eb561745dcb9f145c9792e3a0970844b7bc05b93e 17,decompress 0x2f392178868bba0e5d6bb2e83c9733e0b90f05c75f2e12716fca8b75ac5346b2984394bc78a55c45248d 16,decompress 0x4cb0047d8d63e8871f38f0f8b887b91a3d9cd1eabd0f4a9c79de23caeb 11,decompress 0x4e2006437ab21078904a5481ade3fec11f4b98f763479f923ba0b1d4918e7d8a4df392624292e13495e9249f61244e491c4048c4324541d221788e961 23,decompress 0x24456f21fd590a3c48352a406c11f8b98f96347af923c20b1d8918e9d8a4d21d2637c92e724950ca49495245ec91f7348cb4a45b41224368e929 22,decompress 0x271002af2b7577eaaba5295c972ae2c656ff22b64155a922ad3b15603c2a9d80f6c347b1d03d70e1ea46cf48fc7a1d43cfa01e6edcf2e60793e2 22,decompress 0xf6a047b2ba3d73c9eaf2cf4a267a25e3cf1b1e6a20f2dbc790263c75b9e2f54f08f07814a3bfb01de2e4eed8c773e43b6829da244ecf62739c0 22,decompress 0x4e20064ed6f26fd59323c49752a4aec124cb99236348ff9246a0b22c91913d8b1dd358e420c6f1e63498319be98c0e4c5ec562d56b150798a59ac4ce1 23,decompress 0x24f56f273d59343c49852a4b6c1250b992563490f924720b23091915d8b1d2058e620c6d1e6345db19b158c11ec5f4e62ce2b159b18a552c4e85 22,decompress 0x4e200659d6f2c7d595e3c4ad52a55ec12a6c694ff24a5416511732849193fd8ba102dd00fae7cc573dd9b9d749ce2a6e6eff7343cb9944dcc390e5c66 23,decompress 0x25a56f2cbd59603c4ae52a566c12aac6951f24a64165217328c91941d8ba1f0dd05b8e7e4c73c4a39da81ce350e6fc9735d1b996edcc45ee5cec 22,decompress 0x4e200664d6f31fd598a3c4c352a60ec12fcb997b634bbf925ca0b2dc9196bd8c0faee07607036618188e40bea205595027158109fc0790e0363f0162d 23,decompress 0x26556f323d598c3c4c452a616c1300b997d634bcf925d20b2e09196dd8c0f2120729d0375981803c0b132053690241d81141c07f7e03031017b4 22,decompress 0x13880131b5b98cf54c58f06294a313b01882e4c3d8c61be430a82984244c1f62609eb30252180514bfdb45f854 17,decompress 0x2433c7212d0904c648184e3fe271f4438f70f479b5e3bd3b1d5498e7d3257f392b242956134a9e92539c9297b0944404a04324f41d271788ed61 22,decompress 0x24442721de390b68483632406271f8438f90f47ab5e3c53b1d9498e9d325721d2b37c956724a90ca53bd92924a947734a0b4a4fb41274368ed29 22,decompress 0xaf213576f1aba6315c886ae21e56f6bab6a755aa92ad3a65670d2b274158c38ac2d055e3f2ae75156e80ab3b7557982aa46d54e26aa3e2 21,decompress 0x159a04acaba5633caaf44d574bcab636559442abb7955796aa0263c7099e278cf0da07818c3bf899de10ceec3c772d73b74e9da524ecf4c73dc0 22,decompress 0x24ec2726de3933684976324ae2724c439230f48fb5e46d3b22d49913d3328d3593c20c9b1e64a98324be991d8ac8aad6420f320b358f8e4c78e1 22,decompress 0x24f427271e3935684986324b627250439250f490b5e4753b23149915d332820593e20c991e64a5db24b1591e9cc89c564336320aa58f91ec7a85 22,decompress 0x259c272c5e395f684ad63255e272a61e94f6bca5a76510872854993fd33ac02dd58faea8c5753d9ba8749d3aa6e9aff74a3cba444dd1b90e8866 22,decompress 0x25a4272c9e3961684ae632566272aa1e9516bca6a765208728d49941d33acf0dd5db8eaa4c7524a3a8a81d3b50e9bc974bd1ba46edd1c5ee88ec 22,decompress 0x264c2731de398b684c363260e272fc4397b0f4bbb5e5cd3b2dd4996bd341aaee0ccc30611c82fd4416b2a0ae07053158269fc1290e08e3f0422d 22,decompress 0x265427321e398d684c4632616273004397d0f4bcb5e5d53b2e14996dd341a2120ceb30600782e264166d20aa9d0501d82741c12f7e08831043b4 22,decompress 0x31b0998c78cc5da06298c3138998810cc3c3c61ad730b4e984524c1f4c4a9eb2525212851493db449854 16,decompress 0x4e2006700b337e8f9bbf64db9826d77535ce79aad8cd32d667f5533933998aea61f393024297e134bde925d9c92e7b096c404b44325941d2c1788f161 23,decompress 0x2708b337bec9b9304d94ce6c1cf359b19a85acd2eaa68d1f343ba99aaea6121d3037c97e724bd0ca5dbd92e24a96f734b4b4a59b412c4368f129 22,decompress 0x3120b388e8fc45f66219831077587d33c3c73e1d6c70e16b86faac34aee177430ac3984d1bc223f61075307e81837b7c170d609cc2710027e7e2 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows630 : List ℕ := [decompress 0x30bd7585679c27e5e1144f084bd83e36c1b4460b40b04dbc7e4263f1479f7fb0fb7747d5333e82c9f339cf94c07c5b13e05a9efea8f72ba741c0 22,decompress 0x4f81667bd1f3d7ec9e5304f1eea77a673b4e79d45ace7eaa7236338d5d9c400b33d3599420cc71e6609832fbe9970e4cb6c565956b2b0799559aca4e1 23,decompress 0x27b7d93d2609e7dd4f04ce771cf3b1b19d65ace9eaa7451f3995d9ca2cb3320599620cc51e6605db2fb159711ecb74e658e2b2b9b195552ca685 22,decompress 0x5141668951f443eca1d3050ceea85267420e7a0cd8d042d6817554015d9c400bb702ddb0faed4c5769d9bb3749d92a6ec6ff7603cbaf44dd7390eb466 23,decompress 0x28a8b344e8fa23f650f98286f7542d33a1273d076c68296b40faaa02aebb7f0ddb5b8ed64c7684a3b3a81d9350ec7c9761d1baf6edd745eeb4ec 22,decompress 0x52a1669451f49beca4930522eea90267478e7a38d8d1a2d68c7554595d9c400c25aee1260708e618448e421ea21059507d3f83d21c1dc560e63f06e2d 23,decompress 0x2958b34a68fa4ff652598291f7548533a3e73d1d6c68d96b467aaa2eaec252121229d08f5984403c211321036907e8383defc1d0760e03106fb4 22,decompress 0x13880133a2c99ca3ccdfd866a60333dd1984cccb9ce659b132a5a994ea8c9aba649eb32252190514c7db463854 17,decompress 0x27016b37c369bb21cdb0826d28935f909aafecd329a67ac1339f39996ca6bf39352429a6134d1e92679c9337b0994404c84326341d311788f561 22,decompress 0x27096b37a439b8104d97ce6c721359fd9a8534d25826886d3414499b6ca6b21d3537c9a6724d10ca67bd93324a997734c8b4a63b41314368f529 22,decompress 0x1890b5c461b62290f1084188144c3ef9e1ee430ebfb870a6c36b061ab670cc35861d0c2d0e61446f090fd83bb7c199860ad03043a87ebe2 21,decompress 0x30ca05862bac2d3ce14f2f0922783a88c196f60a8db044bc7e8263f01b1f790cfb2887d5f33e85a9f3e40f90407c5fd3e0531ef580f75b2745c0 22,decompress 0x27c16b3dc369eb21cf208278a893bdf39dbc84ea29a73ac1391fd9c76cb3ed359ec20cf31e6769833abe99cd8ace2ad66e0f336b359a8e4cd0e1 22,decompress 0x27b4873d0209e6a24f07ce777213b1fd9d6534e95827406d39ad99ca5ab3e2059ee20cf11e6765db3ab159ce9cce1c566f36336aa59a91ecd285 22,decompress 0x28a16b44836a2121d0e08286289429f3a11c85067f68214d40960a016cbc202de08faf00c577fd9bbe749deaa6ef2ff7763cbba44ddcb90ee066 22,decompress 0x28a96b44c36a2321d0f08286a8942df3a13c85077f68294d40d60a036cbc2f0de0db8f024c77e4a3bea81deb50ef3c9777d1bba6eddcc5eee0ec 22,decompress 0x29516b4a036a4d21d2408291289481f3a3dc851c7f68d14d46160a2d6cc30c0e17a390bba885b6542c98615d770ab158529fc2890e13e3f09a2d 22,decompress 0x29596b4a436a4f21d2508291a89485f3a3fc851d7f68d94d46560a2f6cc3053a1780f0b84c85ada42cd66159090a81d85341c28f7e1383109bb4 22,decompress 0x33a5a99c0d8cdc8666820332a21987cccbf20659fd32a53194580c9db24bdeb25c5212d514965b44ac54 16,decompress 0x5408029f5494f153a747553822e9b6714d2e9a64bbd308e2970714b05d9c400a75f393a2429ce134e5e92719c9387b09bc404dc4326d41d361788f961 23,decompress 0x2a0c014fea4a7aa9d3b3aa9c9174df38a6b74d335de98c714bc38a5a2ea7521d3a37c9ce724e50ca71bd93824a9bf734dcb4a6db41364368f929 22,decompress 0x271002b46005a1522cf54d671d4b348b5999c2cbba5652eeb26385901c2c717507c34839d041b0e20c46d058fc829d4413a0208edd03e6081be2 22,decompress 0x107a0483aba41b3ca0cf2d05a2682a5e4131b208a2103dbc8182640b00204a9101aa6808ea40245a00ce0ffdd27f9773fb1c1fc0e0fd8ba749c0 22,decompress 0x556802aa54954953aa07554e22ea667152ae9a90bbd468e2a20715085d9c400b49d35a4420d1f1e68c98345be9a20e4d0ec568556b41079a059acfce1 23,decompress 0x2abc01556a4aa6a9d513aaa791753738a9774d495dea3c7151438a862eb49205a4620d1d1e68c5db45b15a211ed0f4e684e2b419b1a0552cfe85 22,decompress 0x56c802b55495a153acc7556422eb1671582e9abcbbd5c8e2ad0715605d9c400bcd02de60faf2cc5795d9bc9749e42a6f1eff78c3cbc544de2390f0c66 23,decompress 0x2b6c015aea4ad2a9d673aab291758f38ac374d5f5deaec7156c38ab22ebcdf0de65b8f2e4c7944a3c9a81e4350f1fc978dd1bc56ede245ef0cec 22,decompress 0x582802c05495f953af87557a22ebc6715dae9ae8bbd728e2b80715b85d9c400c3bc0e1d5770e6618708e437ea21b5950d7158689fc3390e1963f0c62d 23,decompress 0x2c1c01606a4afea9d7d3aabd9175e738aef74d755deb9c715c438ade2ec3b53a1d1090e75987003c371321b3690d41d86941c33f7e190310c7b4 22,decompress 0x13880135b001aca90d5aa66a8ea352459a8ce0d3dd26997734b1c1a40e0d18ba689eb342521a0514cfdb467854 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows660 : List ℕ := [decompress 0x2a06514f9e2a781b53a59e9c5cd4da1fa68e453239a9806b4b922a5924a7ff393f2429f6134f9e927b9c93d7b09e4404f04327741d3b1788fd61 22,decompress 0x2a0e514fde2a7a1b53b59e9cdcd4de1fa6ae453339a9886b4bd22a5b24a7f21d3f37c9f6724f90ca7bbd93d24a9e7734f0b4a77b413b4368fd29 22,decompress 0xb47285a0f12cf0d9672ceb36e65990facb721651ccb2435590912c792563434b15d05890e2c346d610fcb05d4581a02bfedd5f660af7e2 21,decompress 0x163204b16ba5893cac3f2d61226b065e5811b2bfa215f5bcaf42640b942047890186c809674037320087cffb907f8e63fa1a9fc488fdc9274dc0 22,decompress 0x2ab651551e2aa41b55059ea75cd5321fa94e454839aa306b51122a8524b54d35a9c20d4b1e6a298350be9a7d8ad3aad69a0f34cb35a58e4d28e1 22,decompress 0x2abe51555e2aa61b55159ea7dcd5361fa96e454939aa386b51522a8724b54205a9e20d491e6a25db50b15a7e9cd39c569b3634caa5a591ed2a85 22,decompress 0x2b66515a9e2ad01b56659eb25cd58a1fac0e455e39aae06b56922ab124bd802deb8faf58c57abd9bd4749e9aa6f4aff7a23cbd044de7b90f3866 22,decompress 0x2b6e515ade2ad21b56759eb2dcd58e1fac2e455f39aae86b56d22ab324bd8f0debdb8f5a4c7aa4a3d4a81e9b50f4bc97a3d1bd06ede7c5ef38ec 22,decompress 0x2c1651601e2afc1b57c59ebd5cd5e21faece457439ab906b5c122add24c46aee22e07113a888765442c5620a391026187e9fc3e90e1ee3f0f22d 22,decompress 0x2c1e51605e2afe1b57d59ebddcd5e61faeee457539ab986b5c522adf24c4621222a9d1104c886da4420762080f1035987f41c3ef7e1e8310f3b4 22,decompress 0x35b941ac788d586c6a967353731a887cd3b90698e634a1a9a4488d1c924d1eb2665213251498db44c054 16,decompress 0x598c3ecb19d651c3b24fb590526c73b5633ccb1453588c4ac32ab612e89c400a89f3944242a1e1350de92859c9427b0a0c405044328141d4017890161 23,decompress 0x2cce1f65cceb2ae1d937dac8a9363ddab1be658b29ac4e2561d55b0b7428921d4437ca1e7250d0ca85bd94224aa0f73504b4a81b414043690129 22,decompress 0x271002b9b0f5ca672e470d71becb89da5c2532e0c496fdd0b61555aca4ad3f311243488dd04450e2211f9103a887d1b43da021dedd0e66086fe2 22,decompress 0x11220488eba4453ca2144d104bc87fcb43d1b21da210e5bc86c2643587a193390c38685d4942cfb2157690a79884ca642589211555085d0751c0 22,decompress 0x4e2005bfe1edf4ce6f6e1b797d9bba92dd5da6e453370c49b7798db5556d77435fd35af420d771e6b89835bbe9ad0e4d66c56b156b57079ab59ad54e1 23,decompress 0x1c061edf8ce6f8e1b7a7d9bc292dd9da6e9e6373299b8e24dbd556d97435f205af620d751e6b85db5bb15ad11ed674e6b0e2b579b1ab552d5685 22,decompress 0x5aec3ed619d6a9c3b50fb5a6526d23b568bccb405359ec4ace2ab66ae89c400be302df10faf84c57c1d9bdf749ef2a6f76ff7b83cbdb44ded390f6466 23,decompress 0x2d7e1f6b4ceb56e1da97dad3a93695dab47e65a129acfe2567555b37743e3f0df15b8f864c7c04a3dfa81ef350f77c97b9d1bdb6eded45ef64ec 22,decompress 0x5c4c3ee119d701c3b7aa4dbb76adcf996ddf6b6c535b4c4ad92ab6c2e89c400c51aee2860713e6189dd444db2a2623912f158949fc4990e2463f11e2d 23,decompress 0x2e2e1f70cceb82e1dbf7dadf2936f1dab75e65b829adae256cd55b63744512122829d13f5989c2644d6d22600f12c1d89541c49f7e2403111fb4 22,decompress 0x13880137b879bc338ddb866e9f6372a49b8768dbf986d8a636b891b4554d9dd06c9eb362521b0514d7db46b854 17,decompress 0x2cc1c565afdb29c1d92db2c839763a7eb187cd8a31ac443b61954b08a3a93f3949242a4613521e928f9c9477b0a34405184328b41d4517890561 22,decompress 0x2cc9c565efdb2bc1d93db2c8b9763e7eb1a7cd8b31ac4c3b61d54b0aa3a9321d4937ca46725210ca8fbd94724aa3773518b4a8bb414543690529 22,decompress 0xb98e25cb7eae4e0d71ed8b8a7e5c2632e08756fa8eb79d05bb0e2dc46d6d8fcb69d45b3a02d85516bf6eb59cb5ab0d2d4cc1699f2b4be2 21,decompress 0x16f574b76795b9e5adb44d6d4bcb66365af442d54096a5bcb482643471219bf50c70685dcb42db62159f90a1f284cc64250ea115510828e755c0 22,decompress 0x1bf9c4df6fd6f7c1b79db1bbb96dd67e6e463370875b71f2db5546d6a3b6ad35b4c20da31e6ce98366be9b2d8ad92ad6c60f362b35b08e4d80e1 22,decompress 0x1c01c4dfafd6f9c1b7adb1bc396dda7e6e87cb73319b8c3adbd546d8a3b6a205b4e20da11e6ce5db66b15b2e9cd91c56c736362aa5b091ed8285 22,decompress 0x2d71c56b2fdb55c1da8db2d33976927eb447cda031acf43b67154b34a3bee02df68fafb0c57d7d9bea749f4aa6fa2ff7ce3cbe644df2b90f9066 22,decompress 0x2d79c56b6fdb57c1da9db2d3b976967eb467cda131acfc3b67554b36a3beef0df6db8fb24c7d64a3eaa81f4b50fa3c97cfd1be66edf2c5ef90ec 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows690 : List ℕ := [decompress 0x2e21c570afdb81c1dbd72eddcfd6e4f9b6fb65b631ada43b6c954b60a3c5cc0e2da3916ba88b3654589862bd7715b158aa9fc5490e29e3f14a2d 22,decompress 0x2e29c570efdb83c1dbfdb2df3976f27eb747cdb831adac3b6cd54b62a3c5c53a2d80f1684c8b2da458d662b9091581d8ab41c54f7e2983114bb4 22,decompress 0x37a711bcbf4ddf066eb6c372e59b89f8db9f26d8c636b0e9b4550d9a8e4e5eb270521375149b5b44d454 16,decompress 0x4e20058826ac39fa6195630abad844e2c1a42609d13026218068cbf91a5f810a9df394e242a6e13535e92999c94c7b0a5c4052c4329541d4a17890961 23,decompress 0x188a6ac3dfa61b5630bbad84ce2c1e4260bd130362180e8cbfd1a5fa10a9d21d4e37ca6e725350ca99bd94c24aa5f7352cb4a95b414a43690929 22,decompress 0x271002bed355f4fd2f9ab17c5d6bde425edd12f56217a68cbcd1a5e410af19c51cc348e1d046f0e23646d1a8fc8d1d4467a0232edd18e608c3e2 22,decompress 0x11ca048e2ba46f3ca36f2d1aa268d25e4671b232a2118dbc8c02645e9aa2eab116ce28b2eb4572122ae8914b108a1fa44fa322646912842759c0 22,decompress 0x5da4d6ec3f575aacba975dd29c6e848573ba2b98c45cad1ae4235718219c400b8bd35c5420e271e71098387be9c30e4e16c570956b83079c159ae04e1 23,decompress 0x2eda6b765fabaf565d5baee9ce374642b9fd15cd622e5e8d7251ab8e10b8b205c5620e251e7105db87b15c311ee174e708e2b839b1c1552e0685 22,decompress 0x5f04d6f73f57b2acbd575de89c6f3485793a2bc4c45e0d1aef235770219c400bf902dfc0fafdcc57edd9bf5749fa2a6fceff7e43cbf144df8390fbc66 23,decompress 0x2f8a6b7bdfabdb565ebbaef4ce379e42bcbd15e3622f0e8d77d1abba10bf9f0dfc5b8fde4c7ec4a3f5a81fa350fcfc97e5d1bf16edf845efbcec 22,decompress 0x6064d7023f580aacc0175dfe9c6fe4857eba2bf0c45f6d1afa2357c8219c400c67aee33607196618c9d4463b2a31239187158c09fc5f90e2f63f1762d 23,decompress 0x303a6b815fac0756601baeffce37f642bf7d15f9622fbe8d7d51abe610c672123329d197598c8264636d23100f1841d8c141c5ff7e2f031177b4 22,decompress 0x13880139a9a9cc7e8e5d5872aeb393389c8908e3f447198838ba31c4468e1842709eb382521c0514dfdb46f854 17,decompress 0x1884c8c38b66186d30a78184380c185f609e1302e3180304bf96e5f853aa7f3953242a9613549e92a39c9517b0a84405404329f41d4f17890d61 22,decompress 0x188cc8c3cb661a6d30b78184b80c1c5f60be1303e3180b04bfd6e5fa53aa721d5337ca96725490caa3bd95124aa8773540b4a9fb414f43690d29 22,decompress 0xbee645f45b2f93697c3c0bdc5f5ede12f5e317a304bcd6e5e453af170178434bbdd05dd0e2ed46d760fcbadd45d5a02e9edd74660b9fe2 21,decompress 0x178204bbeba5dd3caedf2d76226bae5e5d51b2e9a21745bcb9c2645f3222e36916b808b1e04562fa2af0914f188a0b644ec12265b91294e75dc0 22,decompress 0x2ed4c9760b6bac6d5d4782e93817405fb9de15cce32e53057216eb8c53b96d35cac20e531e72698392be9c8d8ae42ad71e0f38eb35c68e4e30e1 22,decompress 0x2edcc9764b6bae6d5d5782e9b817445fb9fe15cde32e5b057256eb8e53b96205cae20e511e7265db92b15c8e9ce41c571f3638eaa5c691ee3285 22,decompress 0x2f84c97b8b6bd86d5ea782f43817985fbc9e15e2e32f03057796ebb853c0402e018fb008c5803d9c00749ffaa6ffaff7fa3cbfc44dfdb90fe866 22,decompress 0x2f8cc97bcb6bda6d5eb782f4b8179c5fbcbe15e3e32f0b0577d6ebba53c04f0e01db900a4c8024a400a81ffb50ffbc97fbd1bfc6edfdc5efe8ec 22,decompress 0x3034c9810b6c046d600782ff3817f05fbf5e15f8e32fb3057d16ebe453c72c0e38a391c3a88df6546e98636d771b3158d69fc6a90e34e3f1a22d 22,decompress 0x303cc9814b6c066d601782ffb817f45fbf7e15f9e32fbb057d56ebe653c7253a3880f1c04c8deda46ed66369091b01d8d741c6af7e348311a3b4 22,decompress 0x39b321cc2d8e59b4729e0392e01c817ce3f8471b8c38ac11c45b8e194e4f9eb27a5213c5149ddb44e854 16,decompress 0x1388012206f10f78c87074436df219e710b4848542642633211e91079c8837b0414402084310341c8117840561 17,decompress 0x2184390b6f8854e44221920f7b10649482ee6411692076810286c80a52400de1fef18fe8cc7e8743f2df 16,decompress 0x9c400925378923c648e332441d121b7c9043447dd023d0e11d46c8e0fc46dd4235a0119edc8c66045fe2 16,decompress 0x2408111fae88f4f2477cb2388991b9788d46c466882316f1170988b1bc455e3229199130e8895be445c0 16,decompress 0x1388012ba6f15c78cadc665683a2b36f958d34abc2055b1e2aa981541c8a9d8a54aad2a20f150be8a7d9a538e1 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows720 : List ℕ := [decompress 0x2b040957c40ab23c554bb2a847953d38a938a5466c2a16294faa4a750a50cde284f19418cca00744fedf 16,decompress 0x1388012da6f16c78cb5c665a83a2d36f9681f4b398a59bb32cae916454cb1dfe588792c20596044cafb9057866 17,decompress 0x2d16e167930b3128596a02c8d4163f24b1746587c32c0dd95f8bcaf1d8520de28ef19468cca2874512df 16,decompress 0x1388012fa6f17c78cbdc665eadf2f35d978c0cbbcc25d83a2ea8e174ea0b9d945cb152e29f97090cb7e3e5ba2d 17,decompress 0x2f242178538bbeb25d4072e8261736d0b903a5c6832e1ef96f060b7768534de298f194b8cca5074526df 16,decompress 0x4e20047d9bc3e9e31f3198f80e87bdbe3d9eb1ea520f451479db43c854 11,decompress 0x27c803218c090984482b3240c1d1fdc58fad1c7bb663cdbd1dd808ea06c7327d26bb893360496d524a21524d40922c748ec3a468fd22b2c913c7 22,decompress 0x12220e90e60485c2241d99201c58fcd1c7cb663d5bd1e1808ec06c7427d2696c93110496b124aa4924f869201a48f05a4663522a8a91069 21,decompress 0x27c802af20e576602bab315cb46ae2d956f6f2b66015a81aad09f561842a9714f6b747b32a3d7ad1ea22cf4a9e7a2b13cf0e1e6b40f2aca793e4 22,decompress 0xf6ad47b0a63d6d91ea41cf4c867a2d43ce2b1e6554f29867912e3c7071e2300f0e10782cc3bee29de68ceedb2772de3b6c01da034ec93e7381d 22,decompress 0x4f90064ec1d26cc093384497b324ab8b24da39236cc8fb7a46b0122c0d9124fb1de458e050c6e146344f319ec98c198c5ee762da73150958a03ac4e8e 23,decompress 0x24f41d270c093584498b324b38b251a39256cc90b7a473012300d9144fb1d4a58e260c6e0f634203198f58c26ac5c4062d4db151718a746c4e98 22,decompress 0x4f900659c1d2c4c095f844adb3255b8b2a6d994f6f4a5602513472840d93e4fba1ebdd00e8e7f6973cf639d0c1ce19ee6c33735c4b99ca1cc204e5ed0 23,decompress 0x25a41d2c8c0961844aeb325638b2aad99516f4a66025234728c0d9404fba1451d042ce7e0473d95b9de25ce4e2e6d6f734feb99db1cc25ee5c04 22,decompress 0x4f900664c1d31cc098b844c3b3260b8b2fda397b6ccbbb7a5cb012dc0d96a4fc0f8560764f036be81843c0baf60535f02605810d3c07dd6033eb015fd 23,decompress 0x26541d320c098d844c4b326138b301a397d6ccbcb7a5d3012e00d96c4fc0f13e07227036768188e40be4e054c10251d8119ac07b960332901675 22,decompress 0x13e40131b0718c300c5e1062acc312e298868cc3db261ade30ac0184034c193e60a5c3028d1806c4bfdd65f8f7 17,decompress 0x121ad4909364820d240aa51fd1b8fab3c7bf523c8171dd668ea38c739912bbb895b604aad525421529d8e94aa04a2c3a508fd27b2c93bc7 21,decompress 0x12215290f6a4859b2418692011b8fcb3c7cf523d0171e1668ec38c749912b96c959104aab1254a492983494bc34a305a5063527a8a93869 21,decompress 0xaf1525776a2ba0d15caceae3d456e05ab65995a8e2ad264566dd2b2ca958eb4ac26c55ea7aaeac556c38ab2d0556b2aaa22d54a36aa3e4 21,decompress 0x159ad4ac8a6562d92af90d575a8ab456558aaaab30d5520eaa12e3c6a91e2b50f0cd8780343be8d9de59ceefa87700b3b6b31da1c4eccc873c1d 22,decompress 0x24eaa526ed4933364970d24aa3724d67923ea48f02e46acd22c7191332328e4593850c9a1464a4f324ec991dcec8b4e64212b200758f998c7a8e 22,decompress 0x24f2a5272d4935364980d24b23725167925ea49002e472cd23071915323284a593a60c9a0f64a203248f591880c8a9b6422e320e8d8fa6ac7a98 22,decompress 0x259aa52c6d495f364ad0d255a372a7d494e05ca559a512cf2847193f323acebdd58e8eab69752f63a80c1d399ee983374bc4ba4ca1d1a04e8ad0 22,decompress 0x25a2a52cad4961364ae0d2562372abd495005ca659a522cf28c71941323ac451d5c2ceaa0475395ba8e25d3ce2e996f74afeba4db1d1a5ee8804 22,decompress 0x264aa531ed498b364c30d260a372fd6797bea4bb02e5cacd2dc7196b3241a8560cd7d0608782f5ec166be0ae4f05205826d3c12dd608beb041fd 22,decompress 0x2652a5322d498d364c40d2612373016797dea4bc02e5d2cd2e07196d3241a13e0cced0611c82fc9c169820aa270511d8279ac12b9608b2904275 22,decompress 0x31aa918cb50c5cd8628343128d98859cc3fa86180b30ab31841c4c1cc84aa5c2528d1286c493dd6498f7 16,decompress 0x27c8033801a9bf744dd0d66dcc5368cb9ae574d516269eb533d2e99cbf4cc71d30bb8983604bed525e2152ed8e972a04b6c3a5a8fd2cb2c963c7 22,decompress 0x13841a9bc1acdc98a6cafd360ae9ac2c4d4d6a6925d346e89a065ccd71d3096c981104beb125ea492e834973c34b705a5a6352ca8a96069 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows750 : List ℕ := [decompress 0x31203588ee8c441ae2198b1019787d7ec3c5761d1630e6b586d2ec34e3e17cab0aeb584c8bc22a7e10ac707c39836d0c16dd6095967c8027e7e4 22,decompress 0x30b94d855b2c2683e1190f085a983c56c1aaae0b5ab049867e52e3f1741f70d4fb1967d57e3e80d1f32b8f94c47c4583e1ad1ef4b8f738e7401d 22,decompress 0x4f90067c0353dee89ea1acf298a789973bd7e9da574ead6a73a5d390589c6e3b33e4599050cc6146604f32fec997198cb6e7659a732b0959503aca68e 23,decompress 0x27b06b3d2629e665cf05fa7715d3b0589d7ad4e94ba745d1399c79ca0d3334a599260cc60f6602032f8f59726acb4406594db2b17195746ca698 22,decompress 0x51406a895d144035a1d3150c32e852fd420aea0c2c504d6a8125d401c79f200bb7ebddb0e8ed769768f63b30c1d919eec433761c4bafca1d7204eb6d0 23,decompress 0x28a83544ee8a221ad0f98a8699742d7ea125750716282eb540d2ea02e3bb7451db42ced60476995bb3e25d94e2ec56f760febafdb1d725eeb404 22,decompress 0x52a06a945d149835a493152232e902fd478aea382c51ad6a8c25d459c79f200c258561264f08ebe84443c21af61035f07da783dbac1d8160e3eb06dfd 23,decompress 0x2958354a6e8a4e1ad2598a919974857ea3e5751d1628deb54652ea2ee3c2513e1222708e768448e421e4e104c107f3583d72c1d4760e32906e75 22,decompress 0x13e40133a0d19cba0cd86a66a62332659985f8cb95c6585832bad1944b8c9b8e64a5c3228d1906c4c7dd6638f7 17,decompress 0x1381ab9bf954dd82a6dfb936a5a9af994d5ad669da133c4299ce14ccf7135bb89ab604d2d526821533d8e99aa04cac3a648fd31b2c98bc7 21,decompress 0x1385ab9bd054dcf726cb85363329ad5acd4b42690853472a9a12d4cdf713596c9a9104d2b1268a493383499bc34cb05a6463531a8a98869 21,decompress 0x1891abc479562282b10fb98825ac3ee161eccb0ed6b872d0c362161af730cb758632ac2dad61422f0929f83ad0c18b2e0a873045627ebe4 21,decompress 0x30cad5860a6c2cd961441f0948783955c1861e0a15b045a87e92e3f1951f7828fb4b47d5c23e8d59f3cc8f97b87c6b53e1681ef108f77b87441d 22,decompress 0x27c3573df2a9eb054f2f7278cb53bdc29db994eab4273885392b59c7ee33ee459e850cf2146764f33aec99cdcece34e66e12b360759a998cd28e 22,decompress 0x27b4153d3dc9e72d4f070a776653b2b59d7684e910a7465539bdc9cad5b3e4a59ea60cf20f6762033a8f59c880ce29b66e2e336e8d9aa6acd298 22,decompress 0x28a35744b2aa210550ef72864b5429c2a1199506ad6825a140842a01ee3c2ebde08e8f036977ef63be0c1de99eef033777c4bbaca1dca04ee2d0 22,decompress 0x28ab5744f2aa230550ff7286cb542dc2a1399507ad682da140c42a03ee3c2451e0c2cf020477f95bbee25dece2ef16f776febbadb1dca5eee004 22,decompress 0x2953574a32aa4d05524f72914b5481c2a3d9951cad68d5a146042a2dee430c9e1790f0babd85ad7c2cafa15c2b0aa05852d3c28dd613beb099fd 22,decompress 0x295b574a72aa4f05525f7291cb5485c2a3f9951dad68dda146442a2fee43044e17a390bb9385b3042c9da1589f0a91d8539ac28b9613b2909a75 22,decompress 0x33ad599cca8cdc1466bdc3332d198708cbe6465ab532b68194108c9fb84be5c25c8d12d6c4965d64acf7 16,decompress 0x2a05514f9cea79ab53a76a9c1854db05a68d5532b96984d54bb37a59354f90053abb89d3604e6d527221538d8e9c2a04dec3a6e8fd36b2c9b3c7 22,decompress 0x1506a8a7ee753dd5a9dbb54e4c2a6f82d356aa99dcb4c66aa5f9bd2d9a93a96c9d1104e6b1272a49388349c3c34df05a6e63536a8a9b069 21,decompress 0x27c802b46a85a0e72cfd59673b4b34c259982acb6a9655cab266a5919bac79a907b7483b2a41bad20c22d05a9e82ab14130e208b4103aca81be4 22,decompress 0x107ad4838a641ad920c41d05c8682ad44122b208555039868192e40b5420473901eac809da40261200c14ffb547fae53fb351fccdcfdcd47481d 22,decompress 0x556aa2aa39d54b56aa0ed54e30aa660b529aaa9172d469aaa266f50a6a9f200b49e45a4050d1e1468c4f345ec9a2198d0ee7685a7341095a003acfe8e 23,decompress 0x2abd51555ceaa7ab55176aa798553705a96d5549b96a3cd551737a87353494a5a4260d1e0f68c203458f5a226ad0c406854db41171a0746cfe98 22,decompress 0x56caa2b539d5a356acced56430ab160b581aaabd72d5c9aaad66f5626a9f200bcdebde60e8f2f69794f63c90c1e419ef1c3378dc4bc5ca1e2204f0ed0 23,decompress 0x2b6d515adcead3ab56776ab298558f05ac2d555fb96aecd556f37ab3353cd451e642cf2e0479595bc9e25e44e2f1d6f78cfebc5db1e225ef0c04 22,decompress 0x582aa2c039d5fb56af8ed57a30abc60b5d9aaae972d729aab866f5ba6a9f200c3bc9e1d42b0e6be87043c37af61b35f0d605868d3c33dd6193eb0c5fd 23,decompress 0x2c1d51605ceaffab57d76abd9855e705aeed5575b96b9cd55c737adf3543b44e1d09f0e6768708e437e4e1b4c10d51d8699ac33b96193290c675 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows780 : List ℕ := [decompress 0x13e40135b541ac738d5eac6a9da352611a8c14d3b5469ae534b351a4cdcd1cd468a5c3428d1a06c4cfdd6678f7 17,decompress 0x1503b3a7cced3ca169d2db4e096a6c96534fbe995c34c399a5c8352c3c93fbb89fb604fad527c2153dd8e9eaa04f2c3a788fd3bb2c9dbc7 21,decompress 0x1507b3a7eced3da169dadb4e496a6e96535fbe99dc34c799a5e8352d3c93f96c9f9104fab127ca493d8349ebc34f305a786353ba8a9d869 21,decompress 0xb47b35a0ceacfa15672dab3496598962cbfbd655c2b2799590832c73c963374b172a589ad2c322d6129eb06b15810e2bfb415f2caaf7e4 21,decompress 0x1632d4b14a6588d92c341d61486b06d45802b2bf5555f186af52e40bd9a0467501d0a8096d4024b2004b0fffde7fae13fbcc9fc418fd9e474c1d 22,decompress 0x2ab7675519daa542d505b6a712d5312ca95f7d48b86a373351106a8479354e45a9850d4a146a24f350ec9a7dced3b4e69a12b4c075a5998d2a8e 22,decompress 0x2abf675559daa742d515b6a792d5352ca97f7d49b86a3f3351506a86793544a5a9a60d4a0f6a2203508f5a7880d3a9b69a2e34ce8da5a6ad2a98 22,decompress 0x2b67675a99dad142d665b6b212d5892cac1f7d5eb86ae73356906ab0793d8ebdeb8e8f5b697aaf63d40c1e999ef48337a3c4bd0ca1e7a04f3ad0 22,decompress 0x2b6f675ad9dad342d675b6b292d58d2cac3f7d5fb86aef3356d06ab2793d8451ebc2cf5a047ab95bd4e25e9ce2f496f7a2febd0db1e7a5ef3804 22,decompress 0x2c17676019dafd42d7c5b6bd12d5e12caedf7d74b86b97335c106adc7944685622e4f112bd886d7c428162090f102be87ed3c3edd61ebeb0f1fd 22,decompress 0x2c1f676059daff42d7d5b6bd92d5e52caeff7d75b86b9f335c506ade7944613e22a27113938873044247620a391027687f9ac3eb961eb290f275 22,decompress 0x35bd99ac674d5d0a6a96d3524b1a84b0d3fde69ae134bcc9a4418d19e44d25c2668d1326c498dd64c0f7 16,decompress 0x2cc04965b74b28abd92536c86b963b34b1890d8a542c441561b77b09ed4f900544bb8a236050ed528621542d8ea12a0506c3a828fd40b2ca03c7 22,decompress 0x166424b2fba59555ec9a9b6475cb1f9a58d486c5aa16260ab0fbbd85f694496ca211050eb1286a4942834a13c350705a8263540a8aa0069 21,decompress 0x27c802b98245cbba2e455d71a9ab8b345c2a82e08296ffb4b63775adae2d34851237488f2a445ad22153d1056287c8b43d0e21db410e2ca86fe4 22,decompress 0x1122d488ca6444d922190d105a887d0743c2b21d5550e18686d2e43412219dd10c2ae85f5c42ca6a15cd10a24284d5042505211ddd087b47501d 22,decompress 0x4f9005bf848df7746f6abb79535bbeb8dd7346e4a8370829b7242db7776d7ed35fe45af050d76146b84f35bec9ad198d66e76b1a7357095ab03ad568e 23,decompress 0x1c0048dfb746f8abb7a535bc6b8ddb346e890b73541b8c14dbf776d9ed35f4a5af260d760f6b82035b8f5ad26ad64406b14db57171ab746d5698 22,decompress 0x5ae092d66e96a957b50a6da6d72d266968921b40a859e82ace6ef66bda9f200be3ebdf10e8f87697c0f63df0c1ef19ef74337b9c4bdbca1ed204f66d0 23,decompress 0x2d78496b774b56abda9536d3eb969734b4690da1542cfc1567777b37ed3e3451f142cf86047c195bdfe25ef4e2f756f7b8febdbdb1ed25ef6404 22,decompress 0x5c4092e16e970157b7bae5bbcd2dca436dd4db6ca85b482ad96ef6c3da9f200c518562864f13ebe89d5ec4d6be2610f12e05894d3c49dd6243eb11dfd 23,decompress 0x2e284970f74b82abdbf536df6b96f334b7490db8542dac156cf77b63ed45113e2822713e7689dc9c4d9822623912d1d8959ac49b962432911e75 22,decompress 0x13e40137a121bcdd0ddaae6e94d373ae1b8cd0dba426d95036b051b4ddcd9fb46ca5c3628d1b06c4d7dd66b8f7 17,decompress 0x1663cdb2c93d94102c913f643a5b1c3a58c422c55b3622d9b0d80d84ec949bb8a4b60522d529021547d8ea3aa051ac3a8c8fd45b2ca2bc7 21,decompress 0x1667cdb2e93d95102c993f647a5b1e3a58d422c5db3626d9b0f80d85ec94996ca4910522b1290a4947834a3bc351b05a8c63545a8aa2869 21,decompress 0xb9bcd5ca93ae41017193eb88745c36cae0b656ff64b7b2a5bbad2dc22d6da9eb6ab15b30e2d8c056bda0b5ba55aadd2d459569a10b4be4 21,decompress 0x16f14cb75b25b883adb90d6d5a8b64565aeaaad55a96a186b492e435e6a1949d0c08085fa542c4fa151d10a21084ed94256ca11c05087647541d 22,decompress 0x1bff9adf5276f62037927dbbf4add4746e56cb70b65b7210db7016d7d936ae45b4850da2146ce4f366ec9b2dced934e6c612b62075b0998d828e 22,decompress 0x1c079adf9276f82037a27dbc74add8746e884373b65b8db2dbf016d9d936a4a5b4a60da20f6ce203668f5b2880d929b6c62e362e8db0a6ad8298 22,decompress 0x2d779b6b127b54205a827ed374b69074b44845a0b66cf5b367301b35d93eeebdf68e8fb3697d6f63ea0c1f499efa0337cfc4be6ca1f2a04f92d0 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows810 : List ℕ := [decompress 0x2d7f9b6b527b56205a927ed3f4b69474b46845a1b66cfdb367701b37d93ee451f6c2cfb2047d795beae25f4ce2fa16f7cefebe6db1f2a5ef9004 22,decompress 0x2e279b70927b80205bde96dd8e96e508b6e4fdb6b66da5b36cb01b61d945cc9e2d90f16abd8b2d7c58afa2bc2b15a058aad3c54dd629beb149fd 22,decompress 0x2e2f9b70d27b82205bf27edf74b6f074b74845b8b66dadb36cf01b63d945c44e2da3916b938b3304589da2b89f1591d8ab9ac54b9629b2914a75 22,decompress 0x37be69bc49cdd8806e89f373d29b81d0dba106dad936b6c9b4c04d9f644e65c2708d1376c49b5d64d4f7 16,decompress 0x27c802c402361c2cb0c78d8565ec228b60c7db0421d81626c03145fc75afc8254ebb8a7360536d529a2154cd8ea62a052ec3a968fd4ab2ca53c7 22,decompress 0xc442361e2cb0d78d85e5ec268b60e7db0521d81e26c07145fe75afd8254e96ca7110536b129aa494c834a63c352f05a966354aa8aa5069 21,decompress 0x27c802bec235f42caf978d7c65ebdcfb5ec43af5c4d7a628bcceb5e504af1a2d1cb748e32a46fad23622d1aa9e8d2b14670e232b4118aca8c3e4 22,decompress 0x11cad48e0a646ed923641d1ac868d2d44662b232555189868c12e45e11a2e78d16d168b32f4567da2a21d14e268a05944f8a2263ad12c127581d 22,decompress 0x5da08eec0b3759e3ba997dd2a2ee81f773887b9989dcac52e41d771a099f200b8be45c5050e26147104f387ec9c3198e16e7709a7383095c103ae068e 23,decompress 0x2ed84776459baef1dd5cbee9d17744fbb9e43dcdc4ee5e29724ebb8f04b8b4a5c5260e260f710203878f5c326ae14407094db83171c1746e0698 22,decompress 0x5f008ef70b37b1e3bd597de8a2ef31f779087bc589de0c52ef1d7772099f200bf9ebdfc0e8fdf697ecf63f50c1fa19efcc337e5c4bf1ca1f8204fbed0 23,decompress 0x2f88477bc59bdaf1debcbef4d1779cfbbca43de3c4ef0e2977cebbbb04bf9451fc42cfde047ed95bf5e25fa4e2fcd6f7e4febf1db1f825efbc04 22,decompress 0x60608f020b3809e3c0197dfea2efe1f77e887bf189df6c52fa1d77ca099f200c678563364f196be8c95ec636be3110f186058c0d3c5fdd62f3eb175fd 23,decompress 0x30384781459c06f1e01cbeffd177f4fbbf643df9c4efbe297d4ebbe704c6713e33227196768c9c9c63982312391851d8c19ac5fb962f32917675 22,decompress 0x13e40139a119cc164e5bc672b2f393459c83ece390e71b1338b8a1c43ace1c1270a5c3828d1c06c4dfdd66f8f7 17,decompress 0xc417561c1230c435854e2c22f260c15b040a981362c034f5fc98afc93153bb8a9b6054ad52a421551d8ea8aa0542c3aa08fd4fb2ca7bc7 21,decompress 0xc457561e1230d43585ce2c26f260e15b050a981b62c074f5fe98afd9315396ca991054ab12a4a4951834a8bc354305aa06354fa8aa7869 21,decompress 0xbed755f4122f94357c4e2bdc2b5ec152f56c57a69ebcd315e5262f1bc978374bbf2a5ddad2ed22d7629ebaeb15d50e2e9b41742cab9fe4 21,decompress 0x1782d4bbca65dcd92ed41d76486baed45d42b2e955574186b9d2e45ebaa2e43516de48b27145615a2a0a914b628a02444fa7a264c512c9875c1d 22,decompress 0x2ed2eb76024bac86dd49c6e95e57402bb9c155cc6c6e569f72131b8d26396e45ca850e52147264f392ec9c8dcee434e71e12b8e075c6998e328e 22,decompress 0x2edaeb76424bae86dd59c6e9de57442bb9e155cd6c6e5e9f72531b8f263964a5caa60e520f726203928f5c8880e429b71e2e38ee8dc6a6ae3298 22,decompress 0x2f82eb7b824bd886dea9c6f45e57982bbc8155e26c6f069f77931bb926404ebe018e900b69802f64000c1ff99eff8337fbc4bfcca1fda04fead0 22,decompress 0x2f8aeb7bc24bda86deb9c6f4de579c2bbca155e36c6f0e9f77d31bbb2640445201c2d00a0480395c00e25ffce2ff96f7fafebfcdb1fda5efe804 22,decompress 0x3032eb81024c0486e009c6ff5e57f02bbf4155f86c6fb69f7d131be526472c9e3890f1c2bd8ded7c6eafa36c2b1b2058d6d3c6add634beb1a1fd 22,decompress 0x303aeb81424c0686e019c6ffde57f42bbf6155f96c6fbe9f7d531be72647244e38a391c3938df3046e9da3689f1b11d8d79ac6ab9634b291a275 22,decompress 0x39aba9cc090e5a1a72a71393791c80ace3854719b138ba79c44c4e1c984fa5c27a8d13c6c49ddd64e8f7 16,decompress 0x9f2009107b087ab043a3d21bee90c77085ec0429aa2137310821483d8e41aa020ac39048fc81b2c40bc7 16,decompress 0x10c2d885a204296221149107068837864160b208c6903514810d2401ec1feac0feb987ec7a3f3dd 15,decompress 0x9f2009257b0922b048ee62451e921f749037447f2a23dad11d22c8e29e46eb12350e119b408c2ca45fe4 16,decompress 0x240b511f2988f364475072392191bb508d0ac46555230619174b88b3d845558229731138f4897ba4441d 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows840 : List ℕ := [decompress 0x13e4012baf615c560addcc56a3d2b3ee958e44ab85055a142aa4f154330a9dce54b4e2a212950ec8a783a53a8e 17,decompress 0x2b0949574c0ab41e554402a89a953100a95365445c2a11e94fe8ca753050dec284ac141b98a047a4ffdd 16,decompress 0x13e4012daf616c560b5dcc5aa3d2d3ee9681d0b3ed2599ec2ca1816433cb186658b892c3d7960ca0afa0457ad0 17,decompress 0x2d10b167810b3656597892c9389635bcb13fa585142c1b615f4bcaf008521ec28eac146b98a2c7a513dd 16,decompress 0x13e4012faf617c560bddcc5ebdd2f30a978c9cbbd7c5da3d2ea43974af4b9b5e5ca052e2d3970dd4b7bea5b9fd 17,decompress 0x2f22797844cbbcec5d51c2e9c9973980b923a5c7352e17296f650b74ea535ec298ac14bb98a547a527dd 16,decompress 0x4f90047dbd83e9581f3730f88f47bfba3da5c1ea8d0f46c479dd63c8f7 11,decompress 0x4fa006437c52114a90577c817963fba31f5948f7bec79b4a3bb671d4ff8e69324d5912677a92ec649471a49f99244d091cc748cf8a450592256c8eb6c 23,decompress 0x2443cb21fe290aa5483bbe403a31f9948f9bec7ab4a3c3671d8ff8e89324dc552602a92e4e495282493e9243d091f8548ceca45c65222368ebe8 22,decompress 0x27d002af1e5577f12babbd5cb28ae37d56f692b66cd5a9fead126560a52a9744f6aa47b3c13d7f81eabc4f4af47a0673ce359e6924f2ab4790ef 22,decompress 0xf6e567b3863d7851ea69cf4e727a2643ce7a9e6358f2e2e7910d3c6f29e2f88f0a94782ef3bee89de650eeefa772d23b6d99da3fceca4c73844 22,decompress 0x4fa0064ebcb26fe2932a5497bbe4aba324d94923bec8fb4a46b6722cff9129331d7c58e3b8c6d1b6350fb19dd98c784c5fa762d3f31582d8a312c4e91 23,decompress 0x24f3cb273e2934a5498bbe4b3a325194925bec90b4a47367230ff9149331d8fd8e176c6d9f63434b196398c006c5eb562cec3150b98a626c4d0d 22,decompress 0x4fa00659bcb2c7e295ea54adbbe55ba32a77d94f694a56ce51329284ff93e933a14e9d007ae7ec473cb439db59ce1eee6fa87342db99389cc212e5ca2 23,decompress 0x25a3cb2cbe2960a54aebbe563a32ab7d951694a66ce5232928cff940933a1549d029ae7c2c73c1a39d6f5ce746e6c58735d7399425cc4e8e5f8d 22,decompress 0x4fa00664bcb31fe298aa54c3bbe60ba32fd9497bbecbbb4a5cb672dcff96a9340fd9e07467035b58197240b96205325026008117a407ec60343b01698 23,decompress 0x2653cb323e298ca54c4bbe613a33019497dbecbcb4a5d3672e0ff96c9340fdf20762703740818ecc0bc7e051db024ab81150c0767e037a101621 22,decompress 0x13e80131af298cf88c5a9462aef312e8988650c3efa61ad230ad99843fcc1a4c60a3d3023a180d98bfca25f829 17,decompress 0x2433ff213cb9042f48151e3fad91f6578f6cb47949a3b8d51d5fd8e69ca575912b77a956c64a871a539a1297cc944c74a0f8a4f0592756c8ef6c 22,decompress 0x24428f21dff90be5c8317a402d91fa578f8cb47a49a3c0d51d9fd8e89ca57c552b02a9564e4a9282537a1291f4947854a0eca4fc65272368efe8 22,decompress 0xaf147576ffaba1795ccaeae19656e932b61a95abfaad139566a92b2f0558fe0ac3cb55ebd2ae19d568d6ab249556ad2aabc554ad8aa0ef 21,decompress 0x159e56acb86563852afce5574c8ab4f55586b2abc5d5534eaa10d3c6a39e27fcf0f967805e3beb61de95ceeb2c771263b6351da7f4eca7273c44 22,decompress 0x24ea8f26dff933e5c9717a4aad924e57922cb48f49a468d522dfd9129cb287c593bb8c991b64b0fb24dd991f4ec8a7e64305b206258ff84c7a91 22,decompress 0x24f28f271ff935e5c9817a4b2d925257924cb49049a470d5231fd9149cb288fd93976c999f64a34b2463991d6ac89d864217320c4d8f806c790d 22,decompress 0x259a8f2c5ff95fe5cad17a55ad92a59694e934a51aa514af285fd93e9cbac4e9d587aeaac4752b43a8b59d39eee9ba874a2dba4389d1a12e88a2 22,decompress 0x25a28f2c9ff961e5cae17a562d92a996950934a61aa524af28dfd9409cbac549d5a9aea82c7521a3a86f5d3f46e985874bd73a4425d1ce8e8b8d 22,decompress 0x264a8f31dff98be5cc317a60ad92fe5797acb4bb49a5c8d52ddfd96a9cc1ad9e0cb6b062e482f2c41664a0ac67052008277a412ec608c3b04298 22,decompress 0x26528f321ff98de5cc417a612d93025797ccb4bc49a5d0d52e1fd96c9cc1adf20ce81061d982f8fc163b60ae27050ab82750c1267e08fa104221 22,decompress 0x31aa398c7fcc5f966285e312b618895cc3b2c6192630a351847f4c1a724aa3d2523a128d9893ca249829 16,decompress 0x4fa0067017d37c089ba81cdbdb26d6fd35cca9aa41cd38e26795933821998552615913077a97ec64bc71a5d9a12e7cc96cc74b4f8a590592c56c8f36c 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows870 : List ℕ := [decompress 0x27097d379039b9b64d90866c195358839a91c4d22b2688113437e99a55261c553002a97e4e4bd2825d7a12e1f496f854b4eca59c652c2368f3e8 22,decompress 0x31217d88c08c4481e21db3106fd87c21c3c6561d20f0e47186cacc3455617f070afe184ef1c22bd61019f078d783649c16a960956a7d0027e4ef 22,decompress 0x30bf0d8570ac26d3e11ce7084c983cf5c1a6b60bcaf04e2e7e50d3f0041f740cfb6fc7d4213e85f1f3328f96d87c4833e11c1ef2b0f715474044 22,decompress 0x4fa0067c17d3dc089ea81cf2db278efd3bc219da654ea8e273959390839c6553337c5993b8cc51b6610fb2fdd997784cb7a76593f32b82d95312ca691 23,decompress 0x27b2073d36c9e7bf4f0086771953b0839d71c4e92b274011398aa9ca5f3338fd99176cc59f66034b2f63997006cb6b5658ec32b0b995626ca50d 22,decompress 0x5142fa8901144103a1db650cdfa85043420caa0c41d048e281159400aa9f400bb74e9db07aed6c4768b43b3b59d91eeec7a87602dbaf389d7212eb4a2 23,decompress 0x28a97d44c08a2281d0fdb286efd42c21a126550720e82c7140caca02553b7549db29aed42c7681a3b36f5d9746ec458761d73af425d74e8eb78d 22,decompress 0x52a2fa9401149903a49b6522dfa90043478caa3841d1a8e28c159458aa9f400c25d9e1246708db5845724219621032507ef483dd8c1d8020e43b06e98 23,decompress 0x29597d4a408a4e81d25db291efd48421a3e6551d20e8dc71464aca2e55425df21262708f40844ecc21c7e101db07ea183ccfc1d2ae0e7a106e21 22,decompress 0x13e80133a5f19c020cda0666b6c333bf198084cb9946588332b1c1942b0c995464a3d3223a190d98c7ca263829 17,decompress 0x27015737ccc9ba264dbfaa6d3dd35c679aac8cd3e126788f33b3a99870a6b5913577a9a6c64d071a679a1337cc994c74c8f8a630593156c8f76c 22,decompress 0x2709573784c9b9f54d9cea6c0cf359919a9c24d211e68999341ee99a70a6bc553502a9a64e4d1282677a1331f4997854c8eca63c65312368f7e8 22,decompress 0x1890abc466662213310fd5881eec3f9d61e19f0eb2387384c3623e1a3870caa5863c1c2df8614bc7092f583a49c18ad60a1af040ce7e8ef 21,decompress 0x30ce5786386c2d8561469f09673838d6c198be0a3d7044c87e90d3f0661f7130fb3dc7d73a3e8559f319cf97d47c5913e1c21ef11cf71c274444 22,decompress 0x27c1573dccc9ea264f2faa78bdd3bf3a9da33ceae127388f391919c670b3e7c59ebb8cf11b6770fb3add99cf4ece27e66f05b366259af84cd291 22,decompress 0x27b0993d3ea9e6f74f0cea770cf3b1919d7c24e911e74199398e19ca55b3e8fd9e976cf19f67634b3a6399cd6ace1d866e17336c4d9a806cd10d 22,decompress 0x28a157448cca202650efaa863dd42b3aa1033d066468270940847a0070bc24e9e087af02c477eb43beb59de9eeef3a87762dbba389dca12ee0a2 22,decompress 0x28a95744ccca222650ffaa86bdd42f3aa1233d0764682f0940c47a0270bc2549e0a9af002c77e1a3be6f5def46ef058777d73ba425dcce8ee38d 22,decompress 0x2951574a0cca4c26524faa913dd4833aa3c33d1c6468d70946047a2c70c308ce17dc90ba5885ac942c6d615ecf0aa008537a428ec613c3b09a98 22,decompress 0x2959574a4cca4e26525faa91bdd4873aa3e33d1d6468df0946447a2e70c30c4e17bb30bb1f85a76c2cd0215ef90a8ab85350c2867e13fa109a21 22,decompress 0x33a5599c330cd89866bea332f7198ce8cb8ce6599132bc219411cc99c24be3d25c3a12dd98964a24ac29 16,decompress 0x540f329f46f4f2f2a748fd389ee9b4a14d0faa64bed30b8e974554b3749f400a755913a77a9cec64e471a719a1387cc9bcc74dcf8a6d0593656c8fb6c 23,decompress 0x2a0f994fe37a7b7953b47e9ccf74de50a6a7d5335f698dc74be2aa5bba275c553a02a9ce4e4e5282717a1381f49bf854dceca6dc65362368fbe8 22,decompress 0x27d002b47cc5a11bacfbc96723eb367b599282cb3e9652fab26e3591152c7dd107aa483bc141bf820cbc505af48286741235a0892503ab4818ef 22,decompress 0x107e5683b8641b8520c69d05e7282a644127aa0835903e2e8190d40be62048dd01de48091f4033da00940ff9f47f97d3fb719fc8a8fdee874844 22,decompress 0x556f32aa46f54af2aa08fd4e9eea64a1528faa90bed46b8ea245550b749f400b497c5a43b8d1d1b68d0fb45dd9a2784d0fa76853f34182da0312cfe91 23,decompress 0x2abf9955637aa77955147ea7cf753650a967d5495f6a3dc75162aa87ba3498fda4176d1d9f68c34b45639a2006d0eb5684ec3410b9a0626cfd0d 22,decompress 0x56cf32b546f5a2f2acc8fd649eeb14a1580faabcbed5cb8ead455563749f400bcd4e9e607af2ec4794b43c9b59e41eef1fa878c2dbc5389e2212f0ca2 23,decompress 0x2b6f995ae37ad37956747eb2cf758e50ac27d55f5f6aedc756e2aab3ba3cd549e629af2c2c7941a3c96f5e4746f1c5878dd73c5425e24e8f0f8d 22,decompress 0x582f32c046f5faf2af88fd7a9eebc4a15d8faae8bed72b8eb84555bb749f400c3b8ce1d6cf0e5b5871724379621b3250d6008697a433ec61943b0c698 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows900 : List ℕ := [decompress 0x2c1f9960637aff7957d47ebdcf75e650aee7d5755f6b9dc75c62aadfba43bc4e1d6f90e740870ecc37c7e1b1db0d4ab86950c3367e197a10c621 22,decompress 0x13e80135be61ac8dcd5de46a91f3533d9a8940d39f46997d34b719a48a8d1ee868a3d3423a1a0d98cfca267829 17,decompress 0x2a04994f9cda793f53a6d29c4a74daaca6897532b3a981394bb9ba58d127f5913f77a9f6c64f871a7b9a13d7cc9e4c74f0f8a770593b56c8ff6c 22,decompress 0x2a0c994fdcda7b3f53b6d29cca74deaca6a97533b3a989394bf9ba5ad127fc553f02a9f64e4f92827b7a13d1f49e7854f0eca77c653b2368ffe8 22,decompress 0xb464c5a0e6acf9f967368b3653599562cb4b96559cb249c591cdac7689632a4b17c1589f82c3bc5612f4b046758035abf9255f2b4af4ef 21,decompress 0x163656b1786589852c369d61672b06645807aabf3595f62eaf50d40b2620473501cfc809b440329a00ab0ffa5c7face3fa4e1fce6cfdb4474c44 22,decompress 0x2ab499551cdaa53f5506d2a74a7532aca9497548b3aa31395139ba84d13547c5a9bb8d491b6a30fb50dd9a7f4ed3a7e69b05b4c625a5f84d2a91 22,decompress 0x2abc99555cdaa73f5516d2a7ca7536aca9697549b3aa39395179ba86d13548fda9976d499f6a234b50639a7d6ad39d869a1734cc4da5806d290d 22,decompress 0x2b64995a9cdad13f5666d2b24a758aacac09755eb3aae13956b9bab0d13d84e9eb87af5ac47aab43d4b59e99eef4ba87a22dbd0389e7a12f38a2 22,decompress 0x2b6c995adcdad33f5676d2b2ca758eacac29755fb3aae93956f9bab2d13d8549eba9af582c7aa1a3d46f5e9f46f48587a3d73d0425e7ce8f3b8d 22,decompress 0x2c1499601cdafd3f57c6d2bd4a75e2acaec97574b3ab91395c39badcd1446d9e22c6711258886c944280220dc9101b587f7a43eec61ec3b0f298 22,decompress 0x2c1c99605cdaff3f57d6d2bdca75e6acaee97575b3ab99395c79baded1446df222e271131f88676c422ae20bb31034087f50c3e67e1efa10f221 22,decompress 0x35b261ac734d5cfc6a9b4353299a8ab0d3a5c69ace34a4e1a4e6cd1b444d23d2663a132d9898ca24c029 16,decompress 0x59898acb0cf6521fb24d5d903bec710f63241b157ed88a72c31eb611529f400a895914477aa1ec650c71a859a1427cca0cc7504f8a810594056c9036c 23,decompress 0x2cccc565c67b2b0fd936aec89df63c87b1b20d8bbf6c4d3961cf5b0aa9289c554402aa1e4e50d282857a1421f4a0f85504eca81c6540236903e8 22,decompress 0x27d002b9a625ca33ae487d71b56b88875c37eae0a716faa4b60f55ac77ad3905122a488fc1445f82215e9100ce87ef143c35a1d9250e2b486cef 22,decompress 0x11265688f8644585221ce5104c887da743c7aa1d3590e62e86d0d4353121919d0c43e85cef42cd5a1521d0a48284efd4254e2113d5082a475044 22,decompress 0x4fa005bfcc4df4676f70fb796adbb9dedd4876e57eb70a71b7482db4f56d6a935f7c5af3b8d751b6b90fb5bdd9ad784d67a76b13f35782dab312d5691 23,decompress 0x1c04c4df8676f90fb7a6adbc1dedd8876e920b73bf5b8d38dbcf56d8a935f8fdaf176d759f6b834b5b639ad006d66b56b0ec3570b9ab626d550d 22,decompress 0x5ae98ad60cf6aa1fb50d5da63bed210f68a41b417ed9ea72ce1eb669529f400be34e9f107af86c47c0b43dfb59ef1eef77a87b82dbdb389ed212f64a2 23,decompress 0x2d7cc56b467b570fda96aed39df69487b4720da1bf6cfd39674f5b36a93e3549f129af842c7c01a3df6f5ef746f74587b9d73db425ed4e8f678d 22,decompress 0x5c498ae10cf7021fb7a77dbb21edcc836ddabb6d7edb4a72d91eb6c1529f400c51d9e2846713db589d2c44d64a265c912e008957a449ec62443b11e98 23,decompress 0x2e2cc570c67b830fdbf6aedf1df6f087b7520db8bf6dad396ccf5b62a9451df22862713f4089d8fc4d3b6263b312cab89550c4967e247a111e21 22,decompress 0x13e80137b311bc19cddc3e6e9ab372779b821cdbc826dafd36b4e1b43d4d9aa46ca3d3623a1b0d98d7ca26b829 17,decompress 0x2cc31f65b77b29e7d92e6ac860963b0eb191958adb2c433761ab9b0909a935914977aa46c652071a8f9a1477cca34c7518f8a8b0594556c9076c 22,decompress 0x2ccb1f65f77b2be7d93e6ac8e0963f0eb1b1958bdb2c4b3761eb9b0b09a93c554902aa464e5212828f7a1471f4a3785518eca8bc6545236907e8 22,decompress 0xb998f5cbbbae4f3d71f34b8b0e5c3b62e066d6fc26b7bc15bbf82dcbc56daf4b68675b235ad8ae56bc92b5b045aaa92d456969c64b48ef 21,decompress 0x16f70cb770a5b8d3adbce56d4c8b64f55ae6b2d5cad6a62eb490d434c7a19ddd0c79e85f0442dcd215c390a46484f6c424cda11ae50842675444 22,decompress 0x1bfb1edf7776f7e7b79e69bbe08dd70e6e5b637066db7464db6b96d709b6a7c5b4bb8da11b6cf0fb66dd9b2f4ed927e6c705b62625b0f84d8291 22,decompress 0x1c031edfb776f9e7b7ae69bc608ddb0e6e919373db1b8b36dbeb96d909b6a8fdb4976da19f6ce34b66639b2d6ad91d86c617362c4db0806d810d 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows930 : List ℕ := [decompress 0x2d731f6b377b55e7da8e6ad36096930eb45195a0db2cf337672b9b3509bee4e9f687afb2c47d6b43eab59f49eefa3a87ce2dbe6389f2a12f90a2 22,decompress 0x2d7b1f6b777b57e7da9e6ad3e096970eb47195a1db2cfb37676b9b3709bee549f6a9afb02c7d61a3ea6f5f4f46fa0587cfd73e6425f2ce8f938d 22,decompress 0x2e231f70b77b81e7dbdc12dde1d6e632b6fcd5b6db2da3376cab9b6109c5c8ce2ddc916a588b2c94586d62becf15a008ab7a454ec629c3b14a98 22,decompress 0x2e2b1f70f77b83e7dbfe6adf6096f30eb75195b8db2dab376ceb9b6309c5cc4e2dbb316b1f8b276c58d022bef9158ab8ab50c5467e29fa114a21 22,decompress 0x37ac79bcddcddf9e6eb9a373821b8c38dbc646db6c36acd9b4ae4d9c264e63d2703a137d989b4a24d429 16,decompress 0x4fa00588692c3a9c619c930ae4984014c187d60972302e91807acbfb555f9b9a9d5914e77aa6ec653471a999a14c7cca5cc752cf8a950594a56c90b6c 23,decompress 0x188e92c3e9c61bc930be4984814c1c7d60b72303e9180facbff555fbb9a9dc554e02aa6e4e535282997a14c1f4a5f8552ceca95c654a23690be8 22,decompress 0x27d002bef495f54e2f9e497c724bdc7d5ed722f5e917a7acbcf555e5b9af10291caa48e3c146ff8236bc51aaf48d06746635a3292518ab48c0ef 22,decompress 0x11ce568e38646f8523669d1ae728d2644667aa3235918e2e8c10d45fa4a2ee49168148b3924563ea2ab9114f488a29c44feb226d5512ee675844 22,decompress 0x5dad26ec53975b92ba9c95d202ae80fb73ae4b99d25caf5ae46ab71b739f400b8b7c5c53b8e251b7110fb87dd9c3784e17a77093f38382dc1312e0691 23,decompress 0x2ede937669cbafc95d5e4ae98157447db9f725cde92e5fad72755b8fb9b8b8fdc5176e259f71034b87639c3006e16b5708ec3830b9c1626e050d 22,decompress 0x5f0d26f75397b392bd5c95e802af30fb792e4bc5d25e0f5aef6ab773739f400bf94e9fc07afdec47ecb43f5b59fa1eefcfa87e42dbf1389f8212fbca2 23,decompress 0x2f8e937be9cbdbc95ebe4af481579c7dbcb725e3e92f0fad77f55bbbb9bf9549fc29afdc2c7ec1a3f56f5fa746fcc587e5d73f1425f84e8fbf8d 22,decompress 0x606d270253980b92c01c95fe02afe0fb7eae4bf1d25f6f5afa6ab7cb739f400c67d9e33467195b58c92c46364a315c9186008c17a45fec62f43b17698 23,decompress 0x303e938169cc07c9601e4aff8157f47dbf7725f9e92fbfad7d755be7b9c67df233627197408c98fc633b6313b3184ab8c150c5f67e2f7a117621 22,decompress 0x13e80139ba49cca70e5f2472b92392051c81f4e3dc871ba438beb1c4d54e1ee670a3d3823a1c0d98dfca26f829 17,decompress 0x188682c3a9b6187d30a0518452ac1ae9608033022d9804a0bfb3c5f99f2a75915377aa96c654871aa39a1517cca84c7540f8a9f0594f56c90f6c 22,decompress 0x188e82c3e9b61a7d30b05184d2ac1ee960a033032d980ca0bff3c5fb9f2a7c555302aa964e549282a37a1511f4a8785540eca9fc654f23690fe8 22,decompress 0xbef415f54daf93e97c028bdee95ec032f52d97a4a0bcf3c5e59f2f1a55782a4bbfc15ddf82edbc5762f4bac675d435ae9925742b4b9cef 21,decompress 0x178656bbf865dd852ed69d76672bae645d47aae93597462eb9d0d45fa0a2e3e916d2a8b01445774a2a0191496c8a29b44f28226cf112e7c75c44 22,decompress 0x2ed6837629bbac7d5d4052e952b742e9b9c035cc2dae54a17233cb8d9f3967c5cabb8e511b7270fb92dd9c8f4ee427e71f05b8e625c6f84e3291 22,decompress 0x2ede837669bbae7d5d5052e9d2b746e9b9e035cd2dae5ca17273cb8f9f3968fdca976e519f72634b92639c8d6ae41d871e1738ec4dc6806e310d 22,decompress 0x2f86837ba9bbd87d5ea052f452b79ae9bc8035e22daf04a177b3cbb99f4044ea0187b00ac4802b4400b59ff9eeffba87fa2dbfc389fda12fe8a2 22,decompress 0x2f8e837be9bbda7d5eb052f4d2b79ee9bca035e32daf0ca177f3cbbb9f40454a01a9b0082c8021a4006f5fff46ff8587fbd73fc425fdce8feb8d 22,decompress 0x3036838129bc047d600052ff52b7f2e9bf4035f82dafb4a17d33cbe59f4728ce38dc91c2588dec946e6d636ecf1b2008d77a46aec634c3b1a298 22,decompress 0x303e838169bc067d601052ffd2b7f6e9bf6035f92dafbca17d73cbe79f472c4e38bb31c31f8de76c6ed0236ef91b0ab8d750c6a67e34fa11a221 22,decompress 0x39ba09cca6ce59f4728143934a9c8ba4e380c718b638b281c4cf0e1e7c4fa3d27a3a13cd989dca24e829 16,decompress 0x13e801220ca90f91c8737a43780218b210bef48558c42457210719079a0837cc414c7208f89030588156c4076c 17,decompress 0x2198a90b0548549c4225020ef41063e882f0a411d92078c90246c80fd0401951ff238fe15c7eb7a3f380 16,decompress 0x9f4009256549248e48c57244de921e00902a447fc123df811dbc48e2f446c67234359199248c2b445cef 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows960 : List ℕ := [decompress 0x2419591fe188f614475a72399c91b9908d1ea464d62318b9174348b32a456472282b9136f48970044444 16,decompress 0x13e8012baca95c91cad8ae569bd2b3c01587c4abbb85591b2ab0f954f08a9f4e54a7e2a305950dd8a7b1253a91 17,decompress 0x2b11f9572ecab33e554692a801953ad4a93b05442e2a0c714fc4ca721a50d952852394115ca037a4ff80 16,decompress 0x13e8012daca96c91cb58ae5a9bd2d3c01680f4b3d88599682cb6b1643dcb1f505885b2c29d160388afa12578a2 17,decompress 0x2d0a69670b0b3068595bd2c9d1963160b175c585522c08495f9d0af71a5219528f2394615ca2b7a51380 16,decompress 0x13e8012faca97c91cbd8ae5eb802f3b39788ccbbb6a5d9bd2eb72174960b9b245ca002e37a170ec4b7c3a5ba98 17,decompress 0x2f3be178c4cbbe805d5d92e98f9733b4b91565c6a12e0cf96ff40b7442535952992394b15ca537a52780 16,decompress 0x4fa0047db2a3ea471f22b8f86f47bf003da3d1ea3a0f4d9879ca23c829 11,decompress 0x4fb006433f521160905d84813463fac31f72a8f65c4798123bf491d6958e73ca4d0152620692f8a494b8a49e89245f891fdc48dc4245f19221668ea90 23,decompress 0x2441a321dfa90ab0483ec2402c31fb2a8f85c47a8123c7491da958e93ca4d435266ea92c9c4940a24996d2438091cc748d1c24524d220728eac8 22,decompress 0x27d802af0d1576fd2baec15ce54ae0b856f022b6e915ad2aad279560b02a9584f68787b2e13d7359eac84f49727a2193ce821e6cd4f289c79340 22,decompress 0xf6f607b2e33d7681eaa4cf4cf87a3c73ce979e6260f28aa793543c6689e27e8f0ac0783b03beb09deca8ee970772043b7d21daa54eccf273955 22,decompress 0x4fb0064e9a326dfa932b0497ec24aac324f2a9225c48f81246f4922e959133cb1d9ed8e4d6c6e2263492319af58c322c5d1862d5eb15ef58a7dec4ddf 23,decompress 0x24f1a3271fa934b0498ec24b2c32532a9245c49081247749232959153cb1d1558e07ec6d636347b3196fd8c72ec5e6f62cea31597d8a71cc4f43 22,decompress 0x4fb006599a32c5fa95eb04adec255ac32a4b894f024a5e92516552869593f3cba1ba1d0258e7e5173d2139d0a1ce702e6cde7353d3997c9cc666e5d4d 23,decompress 0x25a1a32c9fa960b04aeec2562c32a8b8951024a6e925265528e959413cba1d05d0444e7dfe73d90b9d929ce2c4e6fec73541399709cc568e5d63 22,decompress 0x4fb006649a331dfa98ab04c3ec260ac32ff2a97a5c4bb8125cf492de9596b3cc0f94207739037ee818b240b1a2050930251e81111c0750603353014ee 23,decompress 0x2651a3321fa98cb04c4ec2612c33032a97c5c4bc8125d7492e29596d3cc0fca607691035cf81892c0b8e60533902509811b74072b60342101763 22,decompress 0x13ec0131a6898c7e8c5ac062bb0312b0988ca8c397061a0430bd2184a54c1cf2609ff302c0980484bf9225f92d 17,decompress 0x2436b32105e905d1c815e23fcd31f49d8f6b6c79ed23bf9d1d66f8e65f2570152b2069578a4a8b8a53bf129744947dc4a1c424ff19271668ee90 22,decompress 0x2442f121f5990a2f483e8e404d31f89d8f8b6c7aed23c79d1da6f8e85f2574352b6ea9549c4a80a253701294b6944c74a11c24f24d270728eec8 22,decompress 0xaf178577acabae8d5c93aae16d56fda2b6f395acdead0be5661e2b2b8558cd6ac05e55e5caae86556a08ab335556272aac8554cd2aa340 21,decompress 0x159f60acae3563682af9f15778eab52f5584c2ab15555526aa3543c6bc1e2d64f08bc783a33bf349de274eeada773b43b7e71da9bcec97c73d55 22,decompress 0x24eaf126f599322f497e8e4acd324c9d922b6c8fed246f9d22e6f9125f3289ed93cd6c9a2264a92324af591a30c8abd643deb20fbd8fb22c79df 22,decompress 0x24f2f1273599342f498e8e4b4d32509d924b6c90ed24779d2326f9145f3281559387ec996364a7b3246fd91cdec89d46432fb20e398ff2ec7b43 22,decompress 0x259af12c75995e2f4ade8e55cd32a56d94fda4a5f3a5113b2866f93e5f3acba1d5a58eaa51753213a80a1d3f02e98de74b3d3a47c9d1e66e894d 22,decompress 0x25a2f12cb599602f4aee8e564d32a96d951da4a6f3a5213b28e6f9405f3acd05d5c44ea9fe75390ba8929d3ac4e9bec74b413a4709d1d68e8963 22,decompress 0x264af131f5998a2f4c3e8e60cd32fc9d97ab6cbbed25cf9d2de6f96a5f41a9420cfdd0616482e344161260af390511e82711c1250608b53040ee 22,decompress 0x2652f13235998c2f4c4e8e614d33009d97cb6cbced25d79d2e26f96c5f41aca60cb9f0612582f1cc166720ae9105109827b74122b608c2104363 22,decompress 0x31abc18cd64c58bc62ba331334988274c3ada61bb430be71849bcc197c4a9ff252c0928484939224992d 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows990 : List ℕ := [decompress 0x4fb0067044937edb9ba42cdb15a6d7c135fc99aac74d36da6792d33be7999bc2610153020697f8a4bcb8a5dbf12e74496fdc4b5c4259f192c1668f290 23,decompress 0x270c49378859b82b4d9f9e6c7933598e9a8db4d225a68db7343e099bbc261435306ea97c9c4bc0a25d7012e4b696cc74b51c25924d2c0728f2c8 22,decompress 0x31244988edbc4442e2115b107c187fe7c3de4e1d63b0e36d86c96c35bc617b870acd784f21c225ce1086707a0983735c161e60913a7d8027e740 22,decompress 0x30bdc7856d0c2749e119f30878f83d2fc1a4c60bec3048aa7e7543f16d9f7214fb7c07d7e73e9121f3f24f90ac7c58e3e0db1ef258f76f074155 22,decompress 0x4fb0067c4493dedb9ea42cf215a78fc13bfe79dbe4cea6da7392d3918e9c7bc3339ed994d6cc6226609232faf597322cb5186595eb2bef5957deca5df 23,decompress 0x27b10b3d0569e7f04f0f9e777933b18e9d6db4e925a745b739b789cb123331559907ecc5636607b32f6fd9772ecb66f658ea32b97d9571cca743 22,decompress 0x514892895b744085a1c2b50cf82857cf423c9a0cc75046da8112d403789f600bb7ba1db258ed651769213b30a1d9702ec4de7613d3af7c9d7666eb54d 23,decompress 0x28ac4944edba2242d0f15a86fc142fe7a13e4d0763a82b6d40c96a03bc3b7d05db444ed5fe76990bb3929d92c4ec7ec761413af709d7568eb563 22,decompress 0x52a892945b749885a482b522f82907cf47bc9a38c751a6da8c12d45b789f600c259421273908fee844b24211a21009307e2383ca0c1d47a0e35306cee 23,decompress 0x295c494a6dba4e42d2515a91fc1487e7a3fe4d1d63a8db6d46496a2fbc425ca61269108dcf84492c218e61033907f6e83c56c1d4260e42106f63 22,decompress 0x13ec0133b1219cb6ccd90a66856333f0198f9ccbf926598e32adb194258c9ef0649ff322c0990484c79226392d 17,decompress 0x27056f37fd79baa9cdbbb26d6f335e4d9abb04d36a267ea133b719988ea6b015352069a78a4d0b8a67bf133744997dc4c9c4263f19311668f690 22,decompress 0x270d6f379539b9764d9dc66c49b35b609a8d44d2d4268faf3437999a8ea6b435356ea9a49c4d00a267701334b6994c74c91c26324d310728f6c8 22,decompress 0x1892b7c47ebe2254f10dd988379c3fb8e1e9370eec1871a8c37a861a4770c879862e1c2d35e14c870917383b35c182760a413044327eb40 21,decompress 0x30cf61862e3c2d68614a4f094f983898c182ae0a4bf0478e7eb543f1eb9f754cfb6f27d7713e95b9f3934f95d87c7603e0d41efd40f723a74555 22,decompress 0x27c56f3dfd79eaa9cf2bb278ef33bf719db26cea6a273ea1393609c68eb3e9ed9ecd6cf2226769233aaf59ca30ce2bd66fdeb36fbd9ab22cd1df 22,decompress 0x27b2a73d2ec9e7bccf0dc67749b3b3609d6d44e9d42747af3991d9cb5bb3e1559e87ecf1636767b33a6fd9ccdece1d466f2fb36e399af2ecd343 22,decompress 0x28a56f44bd7a20a9d0ebb2866f342b71a1126d06d828235140b50a008ebc2ba1e0a58f025177f213be0a1def02ef0de7773d3ba7c9dce66ee14d 22,decompress 0x28ad6f44fd7a22a9d0fbb286ef342f71a1326d07d8282b5140f50a028ebc2d05e0c44f01fe77f90bbe929deac4ef3ec777413ba709dcd68ee163 22,decompress 0x29556f4a3d7a4ca9d24bb2916f348371a3d26d1cd828d35146350a2c8ec30e7217ac90b86885a24c2cfba15ca10a91e85311c2850613b53098ee 22,decompress 0x295d6f4a7d7a4ea9d25bb291ef348771a3f26d1dd828db5146750a2e8ec30d2217a4b0ba3985ace42c73e15e530a909853b74282b613c2109b63 22,decompress 0x33b5b99cf5ccdaa666aec333bc998dc4cbc9a65b6032ad4194d40c9a3a4bdff25cc092d484961224ad2d 16,decompress 0x54088a9f28b4f00aa7519d3824e9b0774d067a6593d30252976a14b2eb9f600a750153a2069cf8a4e4b8a71bf1387449bfdc4ddc426df19361668fa90 23,decompress 0x2a0c454fd45a7a0553b8ce9c9274dc3ba6a33d33c9e989294bf50a5b75a754353a6ea9cc9c4e40a271701384b69bcc74dd1c26d24d360728fac8 22,decompress 0x27d802b46225a0a2acf02967466b34935981dacb19d6564eb2494591a82c7bad0787883ae141b35a0cc850597282a1941282208cd50389c81b40 22,decompress 0x107f6083ae341b6820ca4d05cf882bc741297a08261038aa81b5440b112045150181480a3340249a000ecff8ce7fb273fa4a1fcd40fddd674955 22,decompress 0x55688aaa28b5480aaa119d4e24ea607752867a9193d46252a26a150aeb9f600b499eda44d6d1e2268c92345af5a2322d0d186855eb41ef5a07decfddf 23,decompress 0x2abc4555545aa6055518cea79275343ba9633d49c9ea392951750a8775b49155a407ed1d6368c7b3456fda272ed0e6f684ea34197da071ccff43 22,decompress 0x56c88ab528b5a00aacd19d6424eb107758067abd93d5c252ad6a1562eb9f600bcdba1e6258f2e51795213c90a1e4702f1cde78d3d3c57c9e2666f0d4d 23,decompress 0x2b6c455ad45ad2055678ceb292758c3bac233d5fc9eae92956f50ab375bcdd05e6444f2dfe79590bc9929e42c4f1fec78d413c5709e2568f0d63 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1020 : List ℕ := [decompress 0x58288ac028b5f80aaf919d7a24ebc0775d867ae993d72252b86a15baeb9f600c3be721d4a10e7ee870b24371a21b0930d51e86911c33506193530c4ee 23,decompress 0x2c1c4560545afe0557d8cebd9275e43baee33d75c9eb99295c750adf75c3bd221d6530e5cf87092c378e61b3390d509869b74332b6194210c763 22,decompress 0x13ec0135b111ac514d58146aa33352499a80ecd38ce69b2734a4a1a4d40d1dd6689ff342c09a0484cf9226792d 17,decompress 0x2a05814fa45a7961d3a55a9c66b4dba6a685ed320ce984f14bba4a5826a7f0153f2069f78a4f8b8a7bbf13d7449e7dc4f1c4277f193b1668fe90 22,decompress 0x2a0d814fe45a7b61d3b55a9ce6b4dfa6a6a5ed330ce98cf14bfa4a5a26a7f4353f6ea9f49c4f80a27b7013d4b69e4c74f11c27724d3b0728fec8 22,decompress 0xb46c05a122acfb0d672acb3735599d32cb2f565066b2678591d22c713563078b16e158935ac3c8561172b0619580822bfcd55f09caf740 21,decompress 0x163760b16e3589682c3a4d614f8b07c758097abf2615f0aaaf75440b6020491501d86809564039aa00e98ff97a7f8333fb3c1fce90fd89a74d55 22,decompress 0x2ab58155245aa561d5055aa766b533a6a945ed480cea34f1513a4a8426b549eda9cd6d4a226a292350af5a7a30d3abd69bdeb4cfbda5b22d29df 22,decompress 0x2abd8155645aa761d5155aa7e6b537a6a965ed490cea3cf1517a4a8626b54155a987ed49636a27b3506fda7cded39d469b2fb4ce39a5f2ed2b43 22,decompress 0x2b65815aa45ad161d6655ab266b58ba6ac05ed5e0ceae4f156ba4ab026bd8ba1eba58f5a517ab213d40a1e9f02f48de7a33d3d07c9e7e66f394d 22,decompress 0x2b6d815ae45ad361d6755ab2e6b58fa6ac25ed5f0ceaecf156fa4ab226bd8d05ebc44f59fe7ab90bd4929e9ac4f4bec7a3413d0709e7d68f3963 22,decompress 0x2c158160245afd61d7c55abd66b5e3a6aec5ed740ceb94f15c3a4adc26c4694222f391106888624c4247a20ac9103ee87f11c3e5061eb530f0ee 22,decompress 0x2c1d8160645aff61d7d55abde6b5e7a6aee5ed750ceb9cf15c7a4ade26c46ca622e9111239886ce44242620a4b101cf87fb743e2b61ec210f363 22,decompress 0x35b601ac914d5d866a9563539a9a8e98d397a6983334b3c1a4e90d189a4d1ff266c0932484989224c12d 16,decompress 0x5984decb6f76511db24ee59030ac748d6329bb159458881ac35b5610319f600a8901544206a1f8a50cb8a85bf142744a0fdc505c4281f194016690290 23,decompress 0x2cca6f65f7bb2a8ed93772c898563e46b1b4dd8bca2c4c0d61edab0a18a89435446eaa1c9c50c0a285701424b6a0cc75051c28124d40072902c8 22,decompress 0x27d802b99375cbbdae447571bb8b8a465c3942e08196f862b62da5ac612d3a6d1207888ee144535a212e51043287f2143c8221dcd50e09c86f40 22,decompress 0x11276088ee3445682219f11078e87e9343c97a1d2610e0aa86f544349ba19ded0c23a85cc242cee2159190a53684f2842503211b690806275155 22,decompress 0x4fb005bfa6edf77b6f68eb79771bb984dd6466e594370819b7536db6da6d618b5f9edaf4d6d76226b89235baf5ad322d65186b15eb57ef5ab7ded55df 23,decompress 0x1c026edfb7b6f88eb7a771bc184dda466e94db73ca1b8c0cdbeda6d818b5f155af07ed75636b87b35b6fdad72ed666f6b0ea35797dab71cd5743 22,decompress 0x5ae4ded66f76a91db50ee5a630ad248d68a9bb419459e81ace5b5668319f600be3ba1f1258f86517c1213df0a1ef702f74de7b93d3db7c9ed666f654d 23,decompress 0x2d7a6f6b77bb568eda9772d398569646b474dda1ca2cfc0d676dab3618be3d05f1444f85fe7c190bdf929ef2c4f77ec7b9413db709ed568f6563 22,decompress 0x5c44dee16f77011db7a615bb91adcd376dddcb6d945b481ad95b56c0319f600c519422873913fee89c3444d126262c912d1e89511c495062435311cee 23,decompress 0x2e2a6f70f7bb828edbf772df1856f246b754ddb8ca2dac0d6cedab6218c51ca62869113dcf89d1cc4d6722624b12d09895b74492b62442111f63 22,decompress 0x13ec0137a9b9bcdecdda3a6e9dc372611b8918dbd366db2836b031b4b68d98626c9ff362c09b0484d79226b92d 17,decompress 0x2cc57565a31b29675924b2c835163b5cb1908d8aa82c463361beeb09b829301549206a478a520b8a8fbf147744a37dc519c428bf194516690690 22,decompress 0x2ccd7565e31b2b675934b2c8b5163f5cb1b08d8ba82c4e3361feeb0bb8293435496eaa449c5200a28f701474b6a34c75191c28b24d45072906c8 22,decompress 0xb9aba5cb18ae4b3971a58b8b5c5c3502e0c656fee0b7ae15bb35adcc856d972b6a195b2822d8fb96be6ab59a85aa1e2d413969c22b4b40 21,decompress 0x16f5c6b76d05b949adb9f16d78eb652f5ae4c2d5ec16a0aab4b544355d2198c50c59c85da842c96215d710a42284ea04258ca11fb9086e075555 22,decompress 0x1bfd74df6316f7673794b1bbb50dd75c6e550370c65b7422db7ee6d7b836a9edb4cd6da2226ce92366af5b2a30d92bd6c7deb62fbdb0b22d81df 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1050 : List ℕ := [decompress 0x1c0574dfa316f96737a4b1bc350ddb5c6e908b73a81b8e32dbfee6d9b836a155b487eda1636ce7b3666fdb2cded91d46c72fb62e39b0f2ed8343 22,decompress 0x2d75756b231b55675a84b2d33516935cb4508da0a82cf633673eeb35b83eeba1f6a58fb2517d7213ea0a1f4f02fa0de7cf3d3e67c9f2e66f914d 22,decompress 0x2d7d756b631b57675a94b2d3b516975cb4708da1a82cfe33677eeb37b83eed05f6c44fb1fe7d790bea929f4ac4fa3ec7cf413e6709f2d68f9163 22,decompress 0x2e257570a31b81675bd6a2ddeb96e611b6e965b6a82da6336cbeeb61b845ce722dac9168688b224c58fba2bca11591e8ab11c5450629b53148ee 22,decompress 0x2e2d7570e31b83675bf4b2df3516f35cb7508db8a82dae336cfeeb63b845cd222da4b16a398b2ce45873e2be53159098abb74542b629c2114b63 22,decompress 0x37b5d1bc8c4ddd9c6e92c372d41b8d70dbc226daa036b8c9b4fb8d9ee04e5ff270c09374849b1224d52d 16,decompress 0x4fb00588764c3b536183eb0a1ad844aec1bac6092a302a5180440bfa455f8fba9d0154e206a6f8a534b8a99bf14c744a5fdc52dc4295f194a16690a90 23,decompress 0x188f64c3f5361a3eb0b1ad84caec1fac60b2a303a5180c40bfe455fafba9d4354e6eaa6c9c5340a2997014c4b6a5cc752d1c29524d4a07290ac8 22,decompress 0x27d802befb25f5a9af91f57c0d6bdfac5ed2a2f5a517a440bce455e4fbaf195d1c8788e2e146f35a36c851a9728d21946682232cd51889c8c340 22,decompress 0x11cf608e2e346f68236a4d1acf88d3c746697a32261188aa8c35445fd922e1f516cae8b06b457d622a95114d288a35344f1022691512bee75955 22,decompress 0x5daecaec6a77587dba835dd295ee875973a54b994a5ca882e448b719f79f600b8b9edc54d6e262271092387af5c3322e15187095eb83ef5c17dee05df 23,decompress 0x2edf6576753bae3edd51aee9caf747acb9f2a5cda52e5c4172645b8efbb8b155c507ee25637107b3876fdc372ee166f708ea38397dc171ce0743 22,decompress 0x5f0ecaf76a77b07dbd435de895ef375979254bc54a5e0882ef48b771f79f600bf9ba1fc258fde517ed213f50a1fa702fccde7e53d3f17c9f8666fbd4d 23,decompress 0x2f8f657bf53bda3edeb1aef4caf79facbcb2a5e3a52f0c4177e45bbafbbf9d05fc444fddfe7ed90bf5929fa2c4fcfec7e5413f1709f8568fbd63 22,decompress 0x606ecb026a78087dc0035dfe95efe7597ea54bf14a5f6882fa48b7c9f79f600c6794233739197ee8c834463126312c91851e8c111c5f5062f353174ee 23,decompress 0x303f6581753c063ee011aeffcaf7f7acbf72a5f9a52fbc417d645be6fbc67ca633691195cf8c91cc636723124b185098c1b745f2b62f42117763 22,decompress 0x13ec0139bd91ccd4ce58fa7286b3932b9c8eb0e3ca871a9438b101c4914e1bee709ff382c09c0484df9226f92d 17,decompress 0x18875ec3aa16184ab0a3cd8411cc1bc160851b0272980454bfb1d5f8412a701553206a978a548b8aa3bf151744a87dc541c429ff194f16690e90 22,decompress 0x188f5ec3ea161a4ab0b3cd8491cc1fc160a51b0372980c54bff1d5fa412a7435536eaa949c5480a2a3701514b6a84c75411c29f24d4f07290ec8 22,decompress 0xbefaf5f550af92557c1e6bdfc15ec51af57297a454bcf1d5e4412f123978078bbee15dd35aedc8576172bae195d4822e9cd57409cb9f40 21,decompress 0x178760bbee35dd682eda4d764f8bafc75d497ae9261740aab9f5445fd7a2e2551691c8b0f3457e0a2a28d14b948a2a144f15226c751290475d55 22,decompress 0x2ed75f762a1bac4add43cee911d743c1b9c51dcc72ae54557231db8c413969edcacd6e522272692392af5c8a30e42bd71fdeb8efbdc6b22e31df 22,decompress 0x2edf5f766a1bae4add53cee991d747c1b9e51dcd72ae5c557271db8e41396155ca87ee51637267b3926fdc8cdee41d471f2fb8ee39c6f2ee3343 22,decompress 0x2f875f7baa1bd84adea3cef411d79bc1bc851de272af045577b1dbb841404ba201a5900a51803214000a1fff02ff8de7fb3d3fc7c9fde66fe94d 22,decompress 0x2f8f5f7bea1bda4adeb3cef491d79fc1bca51de372af0c5577f1dbba41404d0601c45009fe80390c00929ffac4ffbec7fb413fc709fdd68fe963 22,decompress 0x30375f812a1c044ae003ceff11d7f3c1bf451df872afb4557d31dbe441472e7238ac91c0688de24c6efba36ca11b11e8d711c6a50634b531a0ee 22,decompress 0x303f5f816a1c064ae013ceff91d7f7c1bf651df972afbc557d71dbe641472d2238a4b1c2398dece46e73e36e531b1098d7b746a2b634c211a363 22,decompress 0x39bd79cca84e592a728f3392471c8f04e3946719ca38b151c4c74e19044f9ff27ac093c4849d9224e92d 16,decompress 0x13ec012202510fb5487416436d02180290b40c857144270e210b8907bf083744417dc209c4103f188116640690 17,decompress 0x2188690bdd4851384201420ee010696c8298e41238206499020e480d904004a1ff6a8fec387ec163f2d0 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1080 : List ℕ := [decompress 0x9f600925128925aa48f0e24505921b409007847ee123d3591dc848e17246e1923482119cd48c09c45f40 16,decompress 0x241d811fb8c8f5a0476932393e11bf1c8d25e464982302a917d508b094456d52298711382c895a044555 16,decompress 0x13ec012ba2515cb54ade1c56a0b2b3681589ecabcd655a222aa92154644a9a3054abd2a3de950af4a7fde539df 17,decompress 0x2b02a9570fcab2c6554f62a9cb9539bca93a85465f2a0df94fe38a768650c4a2856a941c38a04164fed0 16,decompress 0x13ec012da2516cb54b5e1c5aa0b2d3681684b0b3ca259a422ca14164e04b19bc58a7a2c3741607c8afe665794d 17,decompress 0x2d1111677f8b36425964a2c8b1163fb0b1504587412c0e115fad0af2c65204a28f6a946c38a2c16512d0 16,decompress 0x13ec012fa2517cb54bde1c5ead02f328178e70bbfdc5da0b2eab21741a0b98925c91e2e311970504b7b525b8ee 17,decompress 0x2f394978d20bbb9e5d5252e91c973670b92125c76e2e05696f840b76c65344a2996a94bc38a5416526d0 16,decompress 0x4fb0047d8943ead51f3870f882c7bda03d9ff1eac08f4484799223c92d 11,decompress 0x4fc0064307f213299055648187a3fc4d1f6778f76a479e3a3bf8d1d7828e631a4d8352639692cd449459a491fd2459291f9f48cb42451f5225a28e866 23,decompress 0x24443d21c3f90b94c83ab24044d1fa778f96a47ae3a3c78d1db828e831a4dfa92651292fcc4942ca49acd240a091ed948cfba45aed225a08eb51 22,decompress 0x27e002af21e5761fabaab15cceeae2d456fc72b6f195af04ad06356194aa9898f6b147b0c23d6b49eae64f4e047a3133cf381e6960f2bda79393 22,decompress 0xf6b3c7b3d33d7469ea3c0f48de7a0173cfd09e61d0f2fbc792c53c70f1e20fcf0e52782ac3bf131de9dceeda87738e3b7e31dae08ec8c673957 22,decompress 0x4fc0064ec3d26c3f93394c97ab24ac4d24e779236a48fe3a46f8d22f8291231b1d7d98e4e8c6c0163425b1929d8c15ac5e5762c293158518a4b0c4f8b 23,decompress 0x24f43d2703f93594c98ab24b44d252779256a490e3a4778d2338291431b1d8418e42ec6d14634c231964d8c4f2c5d5d62c65b153a18a36ec4d39 22,decompress 0x4fc00659c3d2c43f95f94cadab255c4d2a6d494fc74a5f1a514ef2878293e31ba12e5d064ae7de373d20b9dc79ce5e8e6f85734b6b99119cc29ee5c8b 23,decompress 0x25a43d2c83f96194caeab25644d2aad4951c74a6f1a524ef28f8294031ba1ad9d045ae7f6473d0fb9d485ce10ae6efe73561b99f3dcc6a6e5f44 22,decompress 0x4fc00664c3d31c3f98b94cc3ab260c4d2fe7797b6a4bbe3a5cf8d2df8296a31c0f25a070b90378e818d240bf6a053790273d8107dc0740a031b70172a 23,decompress 0x26543d3203f98d94cc4ab26144d3027797d6a4bce3a5d78d2e38296c31c0f82a074f503490818a1c0b8ce05285027ad810e0c07cca03657014d4 22,decompress 0x13f00131b0f18c0fcc5e5262aac313131889dcc3da861b8e30be3184e08c18c660ad4303df18021cbfd6e5f92b 17,decompress 0x24354f2133290535c819963f96b1f7eb8f6f6c798e63be4d1d5158e7aca578352b396954d44a859a53b25290fe9479f4a0b424f1f5275a28ec66 22,decompress 0x2444cb21ea790b994839ae4016b1fbeb8f8f6c7a8e63c64d1d9158e9aca57fa92b512957cc4a82ca5314129566946d94a0fba4faed275a08ef51 22,decompress 0xaf26557753aba9ad5cfd6ae1ed56f1cab6c995aa2aad359566c52b230958ad2ac33255f812aec4d56ce0ab258556f6aaae655496aaa393 21,decompress 0x159b3cacbd356346aaf1bd5702eab7a15583a2abf79551e0aa2c53c7329e2a9cf0e647826b3be5a9defaceebda772393b7931da454eceb273d57 22,decompress 0x24eccb26ea7933994979ae4a96b24feb922f6c8f8e646e4d22d15913acb287d993ce8c980164a25b2429d91caec88526430a3209618f95ac7b8b 22,decompress 0x24f4cb272a7935994989ae4b16b253eb924f6c908e64764d23115915acb2884193c2ec991464ac232464d91abac88cb642743206dd8fcf2c7939 22,decompress 0x259ccb2c6a795f994ad9ae5596b2a5ed94f1cca5c9a517d72851593facbac2e5d5e4aea9e375320ba8c79d3de8e9b8574ab6ba4119d1a9ee888b 22,decompress 0x25a4cb2caa7961994ae9ae5616b2a9ed9511cca6c9a527d728d15941acbacad9d5c5aeab647530fba8485d390ae9afe74b61ba4f3dd1ea6e8b44 22,decompress 0x264ccb31ea798b994c39ae6096b2ffeb97af6cbb8e65ce4d2dd1596bacc1a25a0cf1d061a482fed4166f20a8b90533d8267dc1240a089b70432a 22,decompress 0x2654cb322a798d994c49ae6116b303eb97cf6cbc8e65d64d2e11596dacc1a82a0c9210614382f19c1650a0acf5053ad826e0c12cca08e57040d4 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1110 : List ℕ := [decompress 0x31b3298ca9cc5e6462a6b3125a988facc3bda61a3930b93184454c1eb24aad4253df12821c93d6e4992b 16,decompress 0x4fc006706f137d1a9bbee4dba6a6d2dd35eb69aba3cd328a67ca9339c99996d2618353039697cd44bc59a5db252e0fe96f9f4b4b42591f52c5a28f066 23,decompress 0x270ef137bdc9b94d4d97266c56d35b479a8514d295268a353416e99b6d261fa93051297fcc4bc2ca5d1412e56696ed94b4fba59aed2c5a08f351 22,decompress 0x3126f188d1ac45ee621a6b102dd87dc9c3d5b61dd1f0e14586e54c356d61730b0aad384f99c2381610c4f07ce183658c16c56097b67e0027e793 22,decompress 0x30bfa78568dc26786111bf0802f83fa1c1a3a60b67b04fbc7e6c53f08d1f7f70fb2dc7d5c93e9bc1f3ad8f95347c7473e0511ef950f75b474157 22,decompress 0x4fc0067c6f13dd1a9ebee4f2a6a78add3bdc99db5b4ea28a73ca9393479c76d3337d9994e8cc40166025b2f29d9715acb6576582932b851954b0ca78b 23,decompress 0x27b7b93d29a9e6b74f07267756d3b3479d6514e99527423539ada9cbbc3338419942ecc514660c232f64d974f2cb55d65865b2b3a19536eca539 22,decompress 0x514de289235443dca1d4d50c5ba85393422b6a0da3d0428a814a9402da9f800bb72e5db64aed5e376920bb3c79d95e8ec785760b6baf119d729eeb48b 23,decompress 0x28aef144d1aa23ee50fa6a86add42dc9a135b507d1e8294540e54a036d3b7ad9db45aed7647690fbb3485d910aec6fe76161baff3dd76a6eb744 22,decompress 0x52ade29423549bdca494d5225ba9039347ab6a39a3d1a28a8c4a945ada9f800c2525a120b908f8e844d2421f6a1037907cfb83c8141dcf60e1b706f2a 23,decompress 0x295ef14a51aa4fee525a6a91add485c9a3f5b51dd1e8d94546654a2f6d42582a124f508c90844a1c218ce1028507dc183d9941deb60e65706cd4 22,decompress 0x13f00133bbc19c468cdfb866a9a332b7198724cbd6c65b4732a51194950c9db464ad4323df19021cc7d6e6392b 17,decompress 0x2707d337c809ba6a4db8066d7ab35ce09aad5cd323e67cad33991998d826b835353969a4d44d059a67b25330fe9979f4c8b42631f5315a28f466 22,decompress 0x270fd3378d49b900cd96466c1c1359ab9a847cd295a68901343d599ad826bfa9355129a7cc4d02ca6714133566996d94c8fba63aed315a08f751 22,decompress 0x1893e9c464062235310c03883d5c3ec8e1e3830eb578708fc372b61a6c30cb15860c2c2cb4e14e670960583a58c18f6e0a9c3046267eb93 21,decompress 0x30cb3d863d3c2d46e143c3090df83874c19ef60ae870402e7eac53f0401f7350fb7aa7d5913e9f49f3380f94027c5ab3e0479ef958f736074557 22,decompress 0x27c7d33dc809ea6a4f280678fab3bd919da704ea23e73cad391ab9c6d833e7d99ece8cf00167625b3a29d9ccaece05266f0a3369619a95acd38b 22,decompress 0x27b1a93d2019e7eacf0646771c13b1ab9d647ce995a74101399b09cbf4b3e8419ec2ecf114676c233a64d9cabace0cb66e743366dd9acf2cd139 22,decompress 0x28a7d344880a206a50e806867ab42991a10705066ae8211f40a56a00d83c22e5e0e4af01e377f20bbec79dede8ef385776b6bba119dca9eee08b 22,decompress 0x28afd344c80a226a50f80686fab42d91a12705076ae8291f40e56a02d83c2ad9e0c5af036477f0fbbe485de90aef2fe77761bbaf3ddcea6ee344 22,decompress 0x2957d34a080a4c6a524806917ab48191a3c7051c6ae8d11f46256a2cd843017217b490bbda85ade42ce3a1592d0ab3d8527dc2840a139b709b2a 22,decompress 0x295fd34a480a4e6a52580691fab48591a3e7051d6ae8d91f46656a2ed84309ea17a870ba3385aa142c24215c150abad852e0c28cca13e57098d4 22,decompress 0x33bf499c200cd9a866a01333ea998644cb9c0659ab32a47994958c9b604bed425ddf12d21c9656e4ad2b 16,decompress 0x5402ee9f7b54f22ba7406d385569b19d4d18aa6460530932972614b3809f800a758353a3969ccd44e459a71b25380fe9bf9f4dcb426d1f5365a28f866 23,decompress 0x2a09774ffdaa7b15d3b0369caab4dccea6ac553330298c994bd30a5bc0275fa93a5129cfcc4e42ca71141385669bed94dcfba6daed365a08fb51 22,decompress 0x27e002b44bb5a1ed2cf8ad6701ab3555598672cb62965180b264c590982c7e0107b14838c241ab4a0ce6505e0482b134133820896103bda81b93 22,decompress 0x107b3c83bd341b46a0c3c1058de82817413d0a081d103fbc81ac540a5da04f6901c568080d402aaa00338ffb147f8c03fb261fc4c0fdf0074957 22,decompress 0x5562eeaa7b554a2baa006d4e556a619d5298aa9060546932a226150b809f800b497d9a44e8d1c0168c25b4529da215ad0e5768429341851a04b0cff8b 23,decompress 0x2ab977557daaa715d51036a7aab534cea96c5549302a3c9951530a87c0349841a442ed1d1468cc234564da24f2d0d5d68465b413a1a036ecfd39 22,decompress 0x56c2eeb57b55a22bacc06d64556b119d5818aabc6055c932ad261563809f800bcd2e5e664af2de379520bc9c79e45e8f1f8578cb6bc5119e229ef0c8b 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1140 : List ℕ := [decompress 0x2b69775afdaad315d67036b2aab58cceac2c555f302aec9956d30ab3c03cdad9e645af2f647950fbc9485e410af1efe78d61bc5f3de26a6f0f44 22,decompress 0x5822eec07b55fa2baf806d7a556bc19d5d98aae860572932b82615bb809f800c3b1721d12d0e78e870d2437f6a1b3790d73d8687dc3340a191b70c72a 23,decompress 0x2c1977607daaff15d7d036bdaab5e4ceaeec5575302b9c995c530adfc043b9ea1d4150e490870a1c378ce1b2850d7ad868e0c33cca196570c4d4 22,decompress 0x13f00135a5d9acf68d5c566a80d352aa9a8338d3b14698c034b261a44c0d1f0068ad4343df1a021ccfd6e6792b 17,decompress 0x2a036b4fb90a78c453a1329c7974d984a6848d32786984b54b915a585427f8353f3969f4d44f859a7bb253d0fe9e79f4f0b42771f53b5a28fc66 22,decompress 0x2a0b6b4ff90a7ac453b1329cf974dd84a6a48d3378698cb54bd15a5a5427ffa93f5129f7cc4f82ca7b1413d5669e6d94f0fba77aed3b5a08ff51 22,decompress 0xb45b55a1c82cf62167098b37cb598c22cb245653c2b265a5908aac72a163314b14c2588b4ac3e6561604b0713581382bf9615f3daaf793 21,decompress 0x16333cb17d358946ac33c1610deb0417581d0abf1d15f7bcaf6c540adaa04e4101b108084c403e5a00610ff9227f9e13fb2d1fc454fd95074d57 22,decompress 0x2ab36b55390aa4c4550132a779753184a9448d48786a34b551115a84543547d9a9ce8d48016a225b5029da7caed385269b0a34c961a595ad2b8b 22,decompress 0x2abb6b55790aa6c4551132a7f9753584a9648d49786a3cb551515a8654354841a9c2ed49146a2c235064da7abad38cb69a7434c6dda5cf2d2939 22,decompress 0x2b636b5ab90ad0c4566132b279758984ac048d5e786ae4b556915ab0543d82e5ebe4af59e37ab20bd4c79e9de8f4b857a2b6bd0119e7a9ef388b 22,decompress 0x2b6b6b5af90ad2c4567132b2f9758d84ac248d5f786aecb556d15ab2543d8ad9ebc5af5b647ab0fbd4485e990af4afe7a361bd0f3de7ea6f3b44 22,decompress 0x2c136b60390afcc457c132bd7975e184aec48d74786b94b55c115adc5444625a228b9113da886de442cf620b491038e87e7dc3e40a1e9b70f32a 22,decompress 0x2c1b6b60790afec457d132bdf975e584aee48d75786b9cb55c515ade5444682a22cf511233886a1442eb620a871009087ee0c3ecca1ee570f0d4 22,decompress 0x35ada9ace40d5b106a84c353e59a8610d3922699e134b2d1a4454d19504d2d4267df13221c98d6e4c12b 16,decompress 0x598eeecb06d653b8b244d590e16c7793633a5b144c588f72c3605611a99f800a8983544396a1cd450c59a85b25420fea0f9f504b42811f5405a290066 23,decompress 0x2ccf7765c36b2bdc59326ac8f0b63fc9b1bd2d8b262c4fb961f02b0ad4a89fa944512a1fcc50c2ca8514142566a0ed9504fba81aed405a090351 22,decompress 0x27e002b9bbb5ca1b2e4ee171934b8bc95c24c2e0f716fb52b63025adc2ad3e951231488cc2444b4a21c091062687f9943d3821d9610e3da86f93 22,decompress 0x11233c88fd344546a211bd1002e87cf043dd0a1d1d10e7bc86ec5435dda190d90c77085f8542c4d215f250a74a84c98425ee211c090835275157 22,decompress 0x4fc005bff76df4366f7dc379269bbf0add7c96e44c370f71b774adb7026d6d4b5f7d9af4e8d74016b825b5b29dad15ad66576b029357851ab4b0d578b 23,decompress 0x1c0776df8366f9dc37a269bc70addbc96e9d2b73261b8fb8dbf026d8d4b5f841af42ed75146b8c235b64dad4f2d655d6b065b573a1ab36ed5539 22,decompress 0x5aeeeed606d6abb8b504d5a6e16d279368ba5b404c59ef72ce605669a99f800be32e5f164af85e37c120bdfc79ef5e8f77857b8b6bdb119ed29ef648b 23,decompress 0x2d7f776b436b57dc5a926ad3f0b697c9b47d2da1262cffb967702b36d4be3ad9f145af87647c10fbdf485ef10af76fe7b961bdbf3ded6a6f6744 22,decompress 0x5c4eeee106d703b8b7bc2dbbf26dcf4b6dc9ab6c4c5b4f72d96056c1a99f800c5125a280b913f8e89ded44d6f22634912f3d8947dc4940a241b711f2a 23,decompress 0x2e2f7770c36b83dc5bf26adf70b6f3c9b75d2db8262dafb96cf02b62d4c5182a284f513c9089d19c4d50a2628712fad894e0c49cca2465711cd4 22,decompress 0x13f00137bdd9bc0d8ddf706e89a373c29b8f24dbf4a6d89836bee1b4c08d9b526cad4363df1b021cd7d6e6b92b 17,decompress 0x2cc06d65822b2882592e82c87ab6388eb191b58a88ac42a161a5db0863a9383549396a44d452059a8fb25470fea379f518b428b1f5455a290466 22,decompress 0x2cc86d65c22b2a82593e82c8fab63c8eb1b1b58b88ac4aa161e5db0a63a93fa949512a47cc5202ca8f14147566a36d9518fba8baed455a090751 22,decompress 0xb98365ca112e441171f40b888e5c3112e05416f98eb78c25bab4adce656de04b6b135b3382d89756bcb0b5bd55aac52d47b569c6cb4b93 21,decompress 0x16f7a6b768d5b8782db1bd6d02eb67a15ae3a2d56796a7bcb4ac54341b2190890c20885fd542dd02152390a46c84e22424a82119750818e75557 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1170 : List ℕ := [decompress 0x1bf86cdf4226f682379e81bbfaadd48e6e511370541b746cdb65d6d663b6a7d9b4ce8da0016ce25b6629db2caed90526c70a362961b095ad838b 22,decompress 0x1c006cdf8226f88237ae81bc7aadd88e6e91b373889b8aa0dbe5d6d863b6a841b4c2eda1146cec236664db2abad90cb6c6743626ddb0cf2d8139 22,decompress 0x2d706d6b022b54825a8e82d37ab6908eb451b5a088acf2a16725db3463bee2e5f6e4afb1e37d720beac79f4de8fa3857ceb6be6119f2a9ef908b 22,decompress 0x2d786d6b422b56825a9e82d3fab6948eb471b5a188acfaa16765db3663beead9f6c5afb3647d70fbea485f490afa2fe7cf61be6f3df2ea6f9344 22,decompress 0x2e206d70822b80825bdf56dd91d6e636b6fd05b688ada2a16ca5db6063c5c1722db4916bda8b2de458e3a2b92d15b3d8aa7dc5440a299b714b2a 22,decompress 0x2e286d70c22b82825bfe82df7ab6f08eb751b5b888adaaa16ce5db6263c5c9ea2da8716a338b2a14582422bc1515bad8aae0c54cca29e57148d4 22,decompress 0x37a1b1bc088dda086eba0373ea9b8238dbc6c6da2236aa81b4974d998e4e6d4271df13721c9b56e4d52b 16,decompress 0x4fc005880e6c3a6b618e630a68d8432ec1ba66096f302d6d80192bf87f5f99ea9d8354e396a6cd453459a99b254c0fea5f9f52cb42951f54a5a290866 23,decompress 0x1888e6c3e6b61ae630b68d84b2ec1fa660b6f303d6d80992bfc7f5fb9ea9dfa94e512a6fcc5342ca991414c566a5ed952cfba95aed4a5a090b51 22,decompress 0x27e002bec735f535af97317c346bdfa65ed6f2f5d6d7a192bcc7f5e59eaf165d1cb148e0c246eb4a36e651ae048d3134673823296118bda8c393 22,decompress 0x11cb3c8e3d346f46a363c11a8de8d017467d0a321d118fbc8c2c545e39a2e73116b2e8b1a3457d322ab7914eb68a26b44e64a261fd12e7a75957 22,decompress 0x5da1ceec4d7759ccba8d1dd265ee874d73adeb99addca326e40ff71b3d9f800b8b7d9c54e8e240171025b8729dc315ae165770829383851c14b0e078b 23,decompress 0x2ed8e77666bbaee65d568ee9b2f747a6b9f6f5cdd6ee59937247fb8f9eb8b841c542ee2514710c238764dc34f2e155d70865b833a1c136ee0539 22,decompress 0x5f01cef74d77b1ccbd4d1de865ef374d792debc5adde0326ef0ff7733d9f800bf92e5fc64afdde37ed20bf5c79fa5e8fcf857e4b6bf1119f829efbc8b 23,decompress 0x2f88e77be6bbdae65eb68ef4b2f79fa6bcb6f5e3d6ef099377c7fbbb9ebf9ad9fc45afdf647ed0fbf5485fa10afcefe7e561bf1f3df86a6fbf44 22,decompress 0x6061cf024d7809ccc00d1dfe65efe74d7eadebf1addf6326fa0ff7cb3d9f800c6725a330b91978e8c9ed4636f2313491873d8c07dc5f40a2f1b71772a 23,decompress 0x3038e78166bc06e660168effb2f7f7a6bf76f5f9d6efb9937d47fbe79ec6782a334f5194908c919c6350a31287187ad8c0e0c5fcca2f657174d4 22,decompress 0x13f00139a399cc9ace5b98729a3392cb9c8e98e3dbc71b5b38a649c41fce1e7a70ad4383df1c021cdfd6e6f92b 17,decompress 0x188512c38676182030a049842dcc1a32608edb02869805dcbfad35f8e8aa783553396a94d454859aa3b25510fea879f540b429f1f54f5a290c66 22,decompress 0x188d12c3c6761a2030b04984adcc1e3260aedb0386980ddcbfed35fae8aa7fa953512a97cc5482caa314151566a86d9540fba9faed4f5a090f51 22,decompress 0xbee895f433af91017c024bde325ecedaf58697a5dcbced35e4e8af15b978314bbcc25dcb4aede6576604baf135d5382e9961743dab9f93 21,decompress 0x17833cbbfd35dd46aed3c1760debac175d5d0ae91d1747bcb9ec545f44a2e10116adc8b0124571922a76d14c348a06744f77226b4d12ba275d57 22,decompress 0x2ed51376067bac205d404ae92dd74232b9ceddcc86ae55dd722d3b8ce8b967d9cace8e500172625b9229dc8caee405271f0a38e961c695ae338b 22,decompress 0x2edd1376467bae205d504ae9add74632b9eeddcd86ae5ddd726d3b8ee8b96841cac2ee5114726c239264dc8abae40cb71e7438e6ddc6cf2e3139 22,decompress 0x2f85137b867bd8205ea04af42dd79a32bc8edde286af05dd77ad3bb8e8c042e601e4b009e380320c00c79ffde8ffb857fab6bfc119fda9efe88b 22,decompress 0x2f8d137bc67bda205eb04af4add79e32bcaedde386af0ddd77ed3bbae8c04ada01c5b00b648030fc00485ff90affafe7fb61bfcf3dfdea6feb44 22,decompress 0x30351381067c042060004aff2dd7f232bf4eddf886afb5dd7d2d3be4e8c7217238b491c3da8dede46ee3a3692d1b33d8d67dc6a40a349b71a32a 22,decompress 0x303d1381467c062060104affadd7f632bf6eddf986afbddd7d6d3be6e8c729ea38a871c2338dea146e24236c151b3ad8d6e0c6acca34e571a0d4 22,decompress 0x39b449cc19ce588072812392b71c88c8e3bb671a1a38b771c4b4ce1ba24fad427bdf13c21c9dd6e4e92b 16,decompress 0x13f001221e810f79c8764c434e32190690b72c851a8426a921059907b24830fe4179f208b41031f4815a240466 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1200 : List ℕ := [decompress 0x219f510ba24857984205920e28106acc82db2411f72075d902b4080ea2403d01fef38feaa47ee4c3f0e3 16,decompress 0x9f800925f40923ce48ea92459312138c9031447cc223cb491de648e60446f13235381199608c3da45f93 16,decompress 0x240cf11ff4c8f51a474f02383791b05c8d74246474231ef117b148b7a0455e722954913c98891c644557 16,decompress 0x13f0012bbe815c79cadd5256b262b2719587d8abce8558012aa259542b4a9cae548522a30a15029ca7cb053b8b 17,decompress 0x2b10815785cab228555842a93c953574a9196544e82a0c994f6dca727250fd0284f3941aa4a064c4fce3 16,decompress 0x13f0012dbe816c79cb5d525ab262d271968c94b3bc659a412cb8f164bd0b1f0a5896d2c25c960118afa9e5788b 17,decompress 0x2d116967d90b343e595212c842963bf8b1586586b62c1e795fd4caf688523d028ef3946aa4a2e4c510e3 16,decompress 0x13f0012fbe817c79cbdd525e8e32f24b178170bbf1c5db262ead2174f68b9b785cb3d2e27d970408b79b65bb2a 17,decompress 0x2f3051789e8bb9205d5432e919973508b975a5c5c12e19916fcacb71a8537d0298f394baa4a564c524e3 16,decompress 0x4fc0047dfa03e9e71f3548f8c987b9c63dad41ebdf0f421c79d6e3c92b 11,decompress 0x4fd006433e72133b9044f48197e3fd371f7d58f694479b5e3baed1d6e28e79824dac5264ac92f16494262496d9246f291fb848d15245a892242c8eabc 23,decompress 0x2444bf21df390b9dc8327a405371fbd58f89447ab5e3c2ed1dae28e99824dec92620e92e2d494bc249f052463891d8c48c35a459d5225568e96e 22,decompress 0x27e802af25f576f9aba2795cfaaae12856f6bab65d95adc4ad3305619daa9a6cf695e7b3623d69f9ea520f4b607a3bb3cfda9e6370f2ad279079 22,decompress 0xf6b1e7b1cb3d6101eaeb0f489c7a2273cf139e6e54f288c793453c72f9e27ccf0e767809e3bf4d9def54eea50772d73b6bb1dab88ece60738dd 22,decompress 0x4fd0064ecbf26df39339dc9727a4ad3724fd59229448fb5e46aed22ee29139831d5b18e682c6eb06343c3197718c1e0c5f5162c2c315fad8a4bcc4c07 23,decompress 0x24f4bf271f39359dc9827a4b537253d592494490b5e472ed232e29159831d0258e096c6cc4634d1b190ad8c616c5e8d62d25b15dd58a5c0c4ef8 22,decompress 0x4fd00659cbf2c5f395f9dcad27a55d372a52894f6bca55da517ab286e293f983a1639d023ee7f2d73c0339df4dce38ce6d217354ab990e5cc410e5ee1 23,decompress 0x25a4bf2c9f39619dcae27a565372a9289516bca65da527ab28ee2941983a1e21d0208e7f2373d0db9d105ce446e6d8e7356eb99d89cc08ee5ecc 22,decompress 0x4fd00664cbf31df398b9dcc327a60d372ffd597a944bbb5e5caed2dee296b9840ff66073d3035bb819bbc0b82e050e30270e810a4c077a6037010148e 23,decompress 0x2654bf321f398d9dcc427a61537303d597c944bcb5e5d2ed2e2e296d9840f31e074e9037938184240b43e0543b025118102740775e033ef014e5 22,decompress 0x13f40131b2f98c7ccc5e766289e3134d988f54c3a5061ad730abb184b88c1e6060af43030e980550bfe7c5f967 17,decompress 0x2431bb2139e9058dc818523f9ad1f5c08f7eb4791723b9551d6ed8e760257ac52b4ac957164a826253de52936c947b84a11524fa892742c8eebc 22,decompress 0x24442921cdd90bcf483c6e401ad1f9c08f9eb47a1723c1551daed8e960257ec92b20e9562d4a8bc253c71297829458c4a035a4f9d5275568ed6e 22,decompress 0xaf2145766eabac6d5cb80ae3d656e2e2b62a95addaad2c056657ab2d8958a7eac39e55ed82aeeed56f6aab0dc556b4aaa521549acaa079 21,decompress 0x159b1eac9cb562102af1395744eab627559caaab11955758aa3453c70a1e2374f0f3c7831b3be6b1de700eefac7705c3b6551dabb4ecd8073cdd 22,decompress 0x24ec2926cdd933cf497c6e4a9ad24dc0923eb48f1724695522eed913603285b193e82c9ab064a3c32477191ea2c8858643f5b209798f9e0c7807 22,decompress 0x24f429270dd935cf498c6e4b1ad251c0925eb49017247155232ed9156032802593896c98c464ad1b240ad91d1ac8a4b643bab20b818fe16c7af8 22,decompress 0x259c292c4dd95fcf4adc6e559ad2a7d694e2e4a52aa51381286ed93f603ac639d5a3eeab2d752033a8f4dd3b8ce992174b4aba40e5d1c10e8ae1 22,decompress 0x25a4292c8dd961cf4aec6e561ad2abd69502e4a62aa5238128eed941603ace21d5a08eab237530dba8105d3c46e998e74b6eba4d89d188ee8acc 22,decompress 0x264c2931cdd98bcf4c3c6e609ad2fdc097beb4bb1725c9552deed96b6041af660cb770637782f05c161c60abd30530e826a4c127a608f010408e 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1230 : List ℕ := [decompress 0x265429320dd98dcf4c4c6e611ad301c097deb4bc1725d1552e2ed96d6041a31e0cf270608482e87c168760ace9051118262741275e08bef040e5 22,decompress 0x31b0a18c374c5f3c62b1b3126b188700c3fac6185c30a55184bb4c1d804aaf42530e92855093e7c49967 16,decompress 0x4fd006703e537da19bae54dbc7e6d5e335ccd9aae0cd3a6e678cd339ed9995d261ac5304ac97f164bc2625dde52e36c96fb84b515259a892c42c8f2bc 23,decompress 0x270be5379ca9b98fcd97b66c19b359c19a94dcd219a68b43342f199b5d261ec93020e97e2d4bcbc25dc712e78296d8c4b435a599d52c5568f16e 22,decompress 0x3123e588da1c44e5621c7f105e387dedc3c66e1d7070e53786c66c355d617d8b0aa7f84d48c22d8610eef07f6b834dcc1657e095a67e8027e479 22,decompress 0x30bb9785420c27d661113b0844f83e27c1bcae0b63f0488c7e7453f0d09f7728fb5e27d5ed3e8f91f3334f963e7c5c13e14d9ef198f7574740dd 22,decompress 0x4fd0067c3e53dda19eae54f2c7e78de33bded9da66ceaa6e738cd391c19c75d3335b199682cc6b06603c32f771971e0cb7516582c32bfad954bcca407 23,decompress 0x27b3953d31f9e778cf07b67719b3b1c19d74dce919a7434339aba9caf933302599096cc4c4660d1b2f0ad97616cb68d65925b2bdd5955c0ca6f8 22,decompress 0x5147ca89343441caa1d8fd0cbc6853db420cda0ce0d04a6e810cd402ba9fa00bb7639db23eed72d768033b3f4dd938cec5217614abaf0e5d7410eb6e1 23,decompress 0x28abe544da1a22e550fc7e86de342deda1266d0770682d3740c66a035d3b7e21db208ed7237690dbb3105d9446ec58e7616ebafd89d708eeb6cc 22,decompress 0x52a7ca94343499caa498fd22bc6903db478cda38e0d1aa6e8c0cd45aba9fa00c25f66123d308dbb845bbc2182e100e307d4983cf4c1dc3a0e70106c8e 23,decompress 0x295be54a5a1a4ee5525c7e91de3485eda3e66d1d7068dd3746466a2f5d42531e124e908f938444242143e1043b07c4e83cebc1d4460e3ef06ce5 22,decompress 0x13f40133af919c684cdb9466b1f333789987b4cb99a659c132b4d994198c9d7464af43230e990550c7e7c63967 17,decompress 0x27051537c279ba12cdb8226d30b35e7f9ab3dcd394e67cd333a94998e0a6bac5354ac9a7164d026267de53336c997b84c915263a893142c8f6bc 22,decompress 0x270d15378259b9044d9a526c4ff35a7b9a929cd29a66884f3418599ae0a6bec93520e9a62d4d0bc267c71337829958c4c835a639d5315568f56e 22,decompress 0x18928ac4613e2209710c1188185c3f4a61e9ff0ecf787253c3734e1a7070c95f86362c2c9fe1452309361838dcc18b4e0aed7047767e879 21,decompress 0x30cb1f861cbc2c10614eb30909d83b95c182360a89f0444e7eb453f0139f7094fb30a7d6943e9451f39fcf94107c67b3e1299ef9a4f7382744dd 22,decompress 0x27c5153dc279ea12cf282278b0b3be949db3fcea94e73cd33927b9c6e0b3e5b19ee82cf2b06763c33a7719cea2ce05866ff5b369799a9e0cd007 22,decompress 0x27b04b3d2089e6c2cf0a52774ff3b27b9d729ce99a67404f399c19cb4533e0259e896cf0c4676d1b3a0ad9cd1ace24b66fbab36b819ae16cd2f8 22,decompress 0x28a51544827a2012d0e8228630b42a94a113fd069ee824a740a69a00e0bc2639e0a3ef032d77e033bef4ddeb8cef1217774abba0e5dcc10ee2e1 22,decompress 0x28ad1544c27a2212d0f82286b0b42e94a133fd079ee82ca740e69a02e0bc2e21e0a08f032377f0dbbe105dec46ef18e7776ebbad89dc88eee2cc 22,decompress 0x2955154a027a4c12d248229130b48294a3d3fd1c9ee8d4a746269a2ce0c307a617eef0ba0b85a38c2c6ee15fb30ab0e852a4c287a613f010988e 22,decompress 0x295d154a427a4e12d2582291b0b48694a3f3fd1d9ee8dca746669a2ee0c309d2179090b90f85b0ec2ce4e1598f0a9118522742875e13bef098e5 22,decompress 0x33b4519c09ccd84a66a08332c2998a50cbcfe65a7b32b299949a4c9b824bef425d0e92d5509667c4ad67 16,decompress 0x540e229f02f4f053a74f2d381069b55b4d320a6529d30252971514b05b9fa00a75ac53a4ac9cf164e426271de53836c9bfb84dd1526da893642c8fabc 23,decompress 0x2a0f114fc17a7a29d3b7969c8834deada6b9053394e989294bca8a5a2da75ec93a20e9ce2d4e4bc271c71387829bd8c4dc35a6d9d5365568f96e 22,decompress 0x27e802b47885a00bacf14d673cab344159956acbc81654a6b2494590542c716d0795e83b6241a9fa0c52105b6082bbb413daa0837103ad281879 22,decompress 0x107b1e839cb41a1020ceb10589c82a2741313a08e550388c81b4540bc420405d018a6809e540220a00ab4ffe407fa533fa4a1fc2a0fd8b6748dd 22,decompress 0x556e22aa02f54853aa0f2d4e106a655b52b20a9129d46252a21515085b9fa00b495b1a4682d1eb068c3c345771a21e0d0f516842c341fada04bccfc07 23,decompress 0x2abf1155417aa629d51796a7883536ada979054994ea3929514a8a862db49025a4096d1cc468cd1b450ada2616d0e8d68525b41dd5a05c0cfef8 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1260 : List ℕ := [decompress 0x56ce22b502f5a053accf2d64106b155b58320abd29d5c252ad1515605b9fa00bcd639e623ef2f2d794033c9f4de438cf1d2178d4abc50e5e2410f0ee1 23,decompress 0x2b6f115ac17ad229d67796b288358eadac39055f94eae92956ca8ab22dbcde21e6208f2f237950dbc9105e4446f1d8e78d6ebc5d89e208ef0ecc 22,decompress 0x582e22c002f5f853af8f2d7a106bc55b5db20ae929d72252b81515b85b9fa00c3b7a61d7b30e5bb871bbc3782e1b0e30d70e868a4c337a6197010c48e 23,decompress 0x2c1f1160417afe29d7d796bd8835e6adaef9057594eb99295c4a8ade2dc3b9d21d18f0e7938704243743e1b43b0d5118682743375e193ef0c4e5 22,decompress 0x13f40135bc41ac05cd58a66a9e5352209a8ab4d3e4069a5334a4a1a42a0d18b668af43430e9a0550cfe7c67967 17,decompress 0x2a06394f861a79ce53adfe9c6014db03a68b4d329ea984f14bb66a59e1a7fac53f4ac9f7164f82627bde53d36c9e7b84f115277a893b42c8febc 22,decompress 0x2a0e394fc61a7bce53bdfe9ce014df03a6ab4d339ea98cf14bf66a5be1a7fec93f20e9f62d4f8bc27bc713d7829e58c4f035a779d53b5568fd6e 22,decompress 0xb471c5a030acfe71676feb370059981acb5a5654f4b2678591b32c7f0d6315eb17625889fac352161360b07bb581daabf3715f2d2af479 21,decompress 0x16331eb15cb588102c3eb16109cb062758113abfe555f08caf74540b8e20418501f3880b7f40380200c0cffad27fa7a3fb3c1fcd98fdf8674cdd 22,decompress 0x2ab63955061aa5ce550dfea760153303a94b4d489eaa34f151366a85e1b545b1a9e82d4ab06a23c350771a7ea2d385869bf5b4c979a59e0d2807 22,decompress 0x2abe3955461aa7ce551dfea7e0153703a96b4d499eaa3cf151766a87e1b54025a9896d48c46a2d1b500ada7d1ad3a4b69bbab4cb81a5e16d2af8 22,decompress 0x2b66395a861ad1ce566dfeb260158b03ac0b4d5e9eaae4f156b66ab1e1bd8639eba3ef5b2d7aa033d4f4de9b8cf49217a34abd00e5e7c10f3ae1 22,decompress 0x2b6e395ac61ad3ce567dfeb2e0158f03ac2b4d5f9eaaecf156f66ab3e1bd8e21eba08f5b237ab0dbd4105e9c46f498e7a36ebd0d89e788ef3acc 22,decompress 0x2c163960061afdce57cdfebd6015e303aecb4d749eab94f15c366adde1c46f6622bd31120b88638c42c3a20eef101bb87ea4c3e7a61ef010f08e 22,decompress 0x2c1e3960461affce57ddfebde015e703aeeb4d759eab9cf15c766adfe1c4631e22ce91110f8870ec42446209091039387e2743e75e1ebef0f0e5 22,decompress 0x35b8e1ac184d5f386ab7f353801a8c0cd3ad269a7a34b3c1a4d98d1f864d2f42670e93255098e7c4c167 16,decompress 0x598596cb70b650a0b249159033ec741d63124b1503588936c3195613ee9fa00a89ac5444aca1f1650c26285de54236ca0fb850515281a894042c902bc 23,decompress 0x2ccacb65f85b2a5059348ac899f63e0eb1a9258b81ac4c9b61ccab0bf7289ec94420ea1e2d50cbc285c7142782a0d8c50435a819d5405569016e 22,decompress 0x27e802b99655cbc2ae428171a44b8a0e5c3032e09356ffdcb60ca5ac67ad34911215e88f624449fa216c11077687d4843ddaa1d3710e2d286c79 22,decompress 0x11231e88dcb444102211391044e87fac43d13a1de550e08c86f45434b2a19e150c14085ccf42c912158390a24884e0642526a11329087dc750dd 22,decompress 0x4fd005bfacadf7856f650379489bb99edd60e6e503370935b7248db4ca6d7f735f5b1af682d76b06b83c35b771ad1e0d67516b02c357fadab4bcd5407 23,decompress 0x1c02cadfb856f85037a489bc19edda0e6e892373819b8c9adbcca6d9f735f025af096d74c46b8d1b5b0adad616d668d6b125b57dd5ab5c0d56f8 22,decompress 0x5ae596d670b6a8a0b50915a633ed241d68924b410359e936ce19566bee9fa00be3639f123ef872d7c0033dff4def38cf75217b94abdb0e5ed410f66e1 23,decompress 0x2d7acb6b785b56505a948ad399f6960eb46925a181acfc9b674cab37f73e3e21f1208f87237c10dbdf105ef446f758e7b96ebdbd89ed08ef66cc 22,decompress 0x5c4596e170b700a0b7a67dbb83adca496dd22b6d035b4936d91956c3ee9fa00c51f66283d313dbb89d05c4d1c6266ef12f0e894a4c497a62470111c8e 23,decompress 0x2e2acb70f85b82505bf48adf19f6f20eb74925b881adac9b6cccab63f745131e284e913f9389c87c4d8762610912d118942744975e243ef11ce5 22,decompress 0x13f40137ab29bce14dd9406e922372679b8838dba486da0636b269b4328d9fdc6caf43630e9b0550d7e7c6b967 17,decompress 0x2cc51965badb2907d92496c830d63b59b185158a3c6c4535619bfb087fa93ac5494aca47165202628fde54736ca37b85191528ba894542c906bc 22,decompress 0x2ccd1965fadb2b07d93496c8b0d63f59b1a5158b3c6c4d3561dbfb0a7fa93ec94920ea462d520bc28fc7147782a358c51835a8b9d5455569056e 22,decompress 0xb9a8c5cbd6ae483d71a4ab8b595c278ae0a696f9feb7b625ba9fadc5216db60b6bbb5b3daad86fd6b9b8b59865aa57ad45a569944b4879 21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1290 : List ℕ := [decompress 0x16f396b74205b9d62db1396d44eb66275afcaad563d6a08cb4b4543546219eb50c41e85d8642c92a15d650a14484cf14254d2116fd081fe754dd 22,decompress 0x1bfd18df7ad6f707b79495bbb0cdd7596e478b70a69b7144db5bf6d67fb6a5b1b4e82da2b06ce3c366771b2ea2d90586c7f5b62979b09e0d8007 22,decompress 0x1c0518dfbad6f907b7a495bc30cddb596e8513733c5b8d34dbdbf6d87fb6a025b4896da0c46ced1b660adb2d1ad924b6c7bab62b81b0e16d82f8 22,decompress 0x2d75196b3adb5507da8496d330d69359b44515a03c6cf535671bfb347fbee639f6a3efb32d7d6033eaf4df4b8cfa1217cf4abe60e5f2c10f92e1 22,decompress 0x2d7d196b7adb5707da9496d3b0d69759b46515a13c6cfd35675bfb367fbeee21f6a08fb3237d70dbea105f4c46fa18e7cf6ebe6d89f288ef92cc 22,decompress 0x2e251970badb8107dbd61addeb36e4a2b6e92db63c6da5356c9bfb607fc5c7a62deef16a0b8b238c586ee2bfb315b0e8aaa4c547a629f011488e 22,decompress 0x2e2d1970fadb8307dbf496df30d6f359b74515b83c6dad356cdbfb627fc5c9d22d9091690f8b30ec58e4e2b98f159118aa2745475e29bef148e5 22,decompress 0x37b461bceb4ddc1e6e925372c31b8d64db9446d8f136b4d1b46fcd99fe4e6f42710e9375509b67c4d567 16,decompress 0x4fd0058852cc3b05619a030ab6d845aec18b760974302f01802a2bf9b65f949a9dac54e4aca6f1653426299de54c36ca5fb852d15295a894a42c90abc 23,decompress 0x188d2cc3f0561ba030bb6d84daec1cb760b74303f0180aa2bfdb65fb49a9dec94e20ea6e2d534bc299c714c782a5d8c52c35a959d54a5569096e 22,decompress 0x27e802bee965f582af9d017c5b6bdcb75ed742f5f017a2a2bcdb65e549af1b5d1c95e8e36246e9fa365211ab608d3bb467daa3237118ad28c079 22,decompress 0x11cb1e8e1cb46e10236eb11a89c8d22746713a32e551888c8c34545f4b22ed0116dae8b2db4565ba2aba114f808a30544ea8a266d912d26758dd 22,decompress 0x5daa5aec60b75b40ba96ddd2b5ee816f73ae8b99e05ca546e436d71a939fa00b8b5b1c5682e26b07103c387771c31e0e17517082c383fadc14bce0407 23,decompress 0x2edd2d76705bafa05d5b6ee9daf744b7b9f745cdf02e5aa3725b6b8f49b8b025c5096e24c4710d1b870adc3616e168d70925b83dd5c15c0e06f8 22,decompress 0x5f0a5af760b7b340bd56dde8b5ef316f792e8bc5e05e0546ef36d772939fa00bf9639fc23efdf2d7ec033f5f4dfa38cfcd217e54abf10e5f8410fbee1 23,decompress 0x2f8d2d7bf05bdba05ebb6ef4daf79cb7bcb745e3f02f0aa377db6bbb49bf9e21fc208fdf237ed0dbf5105fa446fcd8e7e56ebf1d89f808efbecc 22,decompress 0x606a5b0260b80b40c016ddfeb5efe16f7eae8bf1e05f6546fa36d7ca939fa00c67f66333d3195bb8c905c631c6316ef1870e8c0a4c5f7a62f7011748e 23,decompress 0x303d2d81705c07a0601b6effdaf7f4b7bf7745f9f02fbaa37d5b6be749c6731e334e9197938c887c6387631109185118c02745f75e2f3ef174e5 22,decompress 0x13f40139b4b1ccc14e5e8072adb3936b9c82dce3dd071bc038aa89c46d8e1d2670af43830e9c0550dfe7c6f967 17,decompress 0x18814ac39226191e30ac8984292c1a36608b730261d80300bfa235f9702a7ac5534aca9716548262a3de55136ca87b85411529fa894f42c90ebc 22,decompress 0x18894ac3d2261b1e30bc8984a92c1e3660ab730361d80b00bfe235fb702a7ec95320ea962d548bc2a3c7151782a858c54035a9f9d54f55690d6e 22,decompress 0xbeca55f4912f98f17c644bde365ecb72f561d7a300bce235e5702f15257815ebbf625dc9faed52176360bafbb5d5daae9371742d2b9c79 21,decompress 0x17831ebbdcb5dc102edeb17609cbae275d513ae9e557408cb9f4545e52a2e8f116a928b3224571b22a5b914b0e8a12244ec022688d12dc075cdd 22,decompress 0x2ed14b76122bad1e5d4c8ae929374236b9cb75cc61ee530172223b8d703965b1cae82e52b07263c392771c8ea2e405871ff5b8e979c69e0e3007 22,decompress 0x2ed94b76522baf1e5d5c8ae9a9374636b9eb75cd61ee5b0172623b8f70396025ca896e50c4726d1b920adc8d1ae424b71fbab8eb81c6e16e32f8 22,decompress 0x2f814b7b922bd91e5eac8af429379a36bc8b75e261ef030177a23bb97040463a01a3f00b2d80203400f4dffb8cff9217fb4abfc0e5fdc10feae1 22,decompress 0x2f894b7bd22bdb1e5ebc8af4a9379e36bcab75e361ef0b0177e23bbb70404e2201a0900b238030dc00105ffc46ff98e7fb6ebfcd89fd88efeacc 22,decompress 0x30314b81122c051e600c8aff2937f236bf4b75f861efb3017d223be5704727a638eef1c20b8de38c6e6ee36fb31b30e8d6a4c6a7a634f011a08e 22,decompress 0x30394b81522c071e601c8affa937f636bf6b75f961efbb017d623be7704729d2389091c10f8df0ec6ee4e3698f1b1118d62746a75e34bef1a0e5 22,decompress 0x39a529cc488e5c7872b22392a49c88d8e3adc7198738ac01c488ce1dc04faf427b0e93c5509de7c4e967 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1320 : List ℕ := [decompress 0x13f4012212590f2e487230436622195890b9588562c4252821026107de48336c417b820915103a888142c406bc 17,decompress 0x219d910b41c8545a4217820f8e106f0482b184106b2073a902aac80adc4024b1fe5c8fe4a07ea303f262 16,decompress 0x9fa0092592c9217248d282448c1219889015e47f6223c9f91d5208e36046fbb235da9193708c2d245c79 16,decompress 0x240c791f72c8f040477ac2382711b89c8d44e4679523023117d148b496454b922894113460894c4444dd 16,decompress 0x13f4012bb2595c2e4ada50569182b3311585b0abe8255ab02aa3c1543c0a9ea2548582a3f5950770a7cbc53807 17,decompress 0x2b00495712cab188555a32a985953a34a9496547752a01594fb80a75f050e4b2845c9414a0a02304fe62 16,decompress 0x13f4012db2596c2e4b5a505a9182d33116847cb3e5a598062cbe9964718b1a4258a952c2c71600e4afc1057ae1 17,decompress 0x2d082167c8cb3436594412c911963638b15ba587882c1b115f11caf5985224b28e5c9464a0a2a3051262 16,decompress 0x13f4012fb2597c2e4bda505ea622f3ec9787a4bbb765d9182ebbb97482cb98e25cb0e2e2a49707a4b7f005b88e 17,decompress 0x2f2639789d0bbf265d4842e887973874b92225c44e2e0eb96f7dcb71ca5364b2985c94b4a0a523052662 16,decompress 0x4fd0047dc963e8b91f2940f84607bcc43daf41eb0e8f455079e7c3c967 11,decompress 0x4fe006434072114590403c815523fa3b1f6608f6514797fa3b9e11d6938e646a4dd152635692de349458a4916d2441a91dce48c27a4550d2248c8e9aa 23,decompress 0x2442a921e0390aa2c8301e4023b1fa608f85147a7fa3c1e11da938e846a4d39d2605292dbc4940d2493852406291e9b48c41245c15224668e82c 22,decompress 0x27f002af15457701aba01d5ccc0ae0a256eff2b63c15ad26ad08d560a2aa9474f6c5a7b12d3d7439ea138f4e167a25c3cfab9e611cf2ed479394 22,decompress 0xf6e747b2b43d63e9eade0f4bd67a2593cfe89e601cf2b66793493c6aa1e280cf0a8a780073be8e9de980ee944771fe3b6781daa4cec91a73b60 22,decompress 0x4fe0064eaa926e03932a2c9701e4aa3b24e609225148f7fa469e122e9391246b1dde58e156c6c8b634c5319c618c50ec5dd262cd0b151958a6fac4cb5 23,decompress 0x24f2a927203934a2c9801e4b23b25260924514907fa471e12329391446b1d1dd8e700c6c166347cb194918c35ec5d7d62ce3315b998a270c4c30 22,decompress 0x4fe00659aa92c60395ea2cad01e55a3b2a4a294eff4a53c2514c12869393e46ba1aadd0748e7e9273dd5b9d28dce1e4e6d07735c2b998ddcc01ee5e1f 23,decompress 0x25a2a92ca03960a2cae01e5623b2a8a2950ff4a63c2524c128e9394046ba16f9d0288e7c7373c3339dce1ce110e6f4c73542b99529cc210e5cbc 22,decompress 0x4fe00664aa931e0398aa2cc301e60a3b2fe6097a514bb7fa5c9e12de9396a46c0f36a07699037028183d40b8de050ef026f481136c0758e0362d0166f 23,decompress 0x2652a93220398ca2cc401e6123b3026097c514bc7fa5d1e12e29396c46c0fc7e076b703782819b6c0bd76053330277b8116ec07e8a0318d016f4 22,decompress 0x13f80131aaa18c80cc5a8a628073128e988980c3944619fe30a78184a4cc191a6084130351180bf0bf9825fa29 17,decompress 0x243775213ad904ce4810aa3f93d1f56a8f6dd4799263bbb91d6108e65aa57d152b356955e34a858a53835290b6945ce4a027a4f50d2748c8edaa 22,decompress 0x24405521fba90bd6c836724013d1f96a8f8dd47a9263c3b91da108e85aa5739d2b052955bc4a80d2530c5291c29469b4a04124fc15274668ec2c 22,decompress 0xaf02a577dd2ba6715cad4ae1ba56f24ab67715ac20ad0b556716ab24b558d0eac3ad55f85aae97156eaeab047557b52aa1395493caa394 21,decompress 0x159e74acab45623eaaf7ad574b2ab7d155803aab6cd556f0aa3493c6151e2ee8f0f5a7819c3be4f1de5a8eeb74772493b6ee1da840ec96a73f60 22,decompress 0x24e85526fba933d6c976724a93d24d6a922dd48f92646bb922e109125ab28de593956c988b64ac5324c6191ba4c89a164232b20df58fd0ec78b5 22,decompress 0x24f055273ba935d6c986724b13d2516a924dd490926473b9232109145ab281dd93f00c981664a7cb2449191afac89c6643733204e18fb5ec7830 22,decompress 0x2598552c7ba95fd6cad6725593d2a5ba94f24ca5772512d52861093e5abacaadd5f48eaa92753d5ba828dd39e4e990774bc2ba48ddd181ee8a1f 22,decompress 0x25a0552cbba961d6cae6725613d2a9ba95124ca6772522d528e109405abac6f9d5a88ea873752333a8ce1d3910e9b4c74b42ba4529d1a10e88bc 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1350 : List ℕ := [decompress 0x26485531fba98bd6cc36726093d2fd6a97add4bb9265cbb92de1096a5ac1a36a0ce050607a82f1bc161de0ae99052f482736c1258e08e2d0426f 22,decompress 0x265055323ba98dd6cc46726113d3016a97cdd4bc9265d3b92e21096c5ac1ac7e0cf050636d82faec166660aeb70537b8276ec12e8a0898d042f4 22,decompress 0x31a1518cee8c5f5a6299c3124f1885a8c3b7461a4930aee184840c196a4a84125351128bf09398249a29 16,decompress 0x4fe0067062d37c199ba4ecdbbae6d1bd35d4a9ab26cd326a67a8533911999b7a61d153035697de34bc58a5d8352e0b696dce4b427a5950d2c48c8f1aa 23,decompress 0x270e2d3789d9b975cd94466c29535a4d9a84d4d250a68833340de99bb7a6139d3005297dbc4bc0d25d0c52e1c296e9b4b441259c152c4668f02c 22,decompress 0x31262d88c19c444ee21baf101bd87d11c3ca561d9370e13586d42c35b7e174b70ad0f84c4ec2385e1097307eaf83447c1716e09daa7f0027e794 22,decompress 0x30bd698547dc27bc6117af084b383fd1c1a03e0bceb04b667e7493f00c9f7274fb1bc7d5113e98b1f3528f95d67c64d3e04d1ef508f76de74360 22,decompress 0x4fe0067c62d3dc199ea4ecf2bae789bd3bd119daa54ea26a73a853924d9c7b7b33de599156cc48b660c532fc619750ecb5d2658d0b2b195956faca4b5 23,decompress 0x27b13b3d2eb9e66f4f0446772953b24d9d64d4e950a7403339b6f9cb8b3331dd99700cc4166607cb2f4919735ecb57d658e332bb9995270ca430 22,decompress 0x514c5a890334409da1d75d0c37a852234214aa0d26d0426a812854036f9fc00bb7aaddb748ed692769d5bb328dd91e4ec507761c2baf8ddd701eeb61f 23,decompress 0x28ae2d44c19a224ed0fbae869bd42d11a12a55079368293540d42a03b7bb76f9db288ed473768333b3ce1d9110ec74c76142baf529d7210eb4bc 22,decompress 0x52ac5a940334989da4975d2237a902234794aa3926d1a26a8c28545b6f9fc00c2536a1269908f028443d4218de100ef07e6d83cb1c1dbd20e62d06e6f 23,decompress 0x295e2d4a419a4e4ed25bae919bd48511a3ea551d9368d93546542a2fb7c25c7e126b708f82845b6c21d761033307edd83dd141ddee0e18d06ef4 22,decompress 0x13f80133b8b19c064cd93a66aeb3326f198444cba9465a4d32a4d194508c9ede6484132351190bf0c798263a29 17,decompress 0x27058f37c859bac0cdbde66d2f935db69aa704d3f5e67f2f33b679980326bd15353569a5e34d058a67835330b6995ce4c827a6350d3148c8f5aa 22,decompress 0x270d8f379819b9bccd9d9e6c36d358e09a9ebcd2e5e6890b3417c99a0326b39d350529a5bc4d00d2670c5331c29969b4c841263c15314668f42c 22,decompress 0x1892c7c4642e2260710ef38817cc3fb3e1e6db0e9c1873d7c37cbe1a01b0cc5b8612dc2d43e1413b0961783847c19b560ad5f044b87eb94 21,decompress 0x30ce75862b4c2c3ee14de3093d783807c18d9e0af47044b27eb493f0429f7604fb2f87d7673e9639f36d8f96f27c4e03e1eb9efe5cf700c74760 22,decompress 0x27c58f3dc859eac0cf2de678af93bf679dadb4eaf5e73f2f390e09c60333ede59e956cf08b676c533ac619cba4ce1a166e32b36df59ad0ecd0b5 22,decompress 0x27b3033d3799e6be4f0d9e7736d3b0e09d7ebce9e5e7410b398069cb63b3e1dd9ef00cf0166767cb3a4919caface1c666f733364e19ab5ecd030 22,decompress 0x28a58f44885a20c0d0ede6862f942b67a10db506382827af40b97a00033c2aade0f48f029277fd5bbe28dde9e4ef107777c2bba8dddc81eee21f 22,decompress 0x28ad8f44c85a22c0d0fde686af942f67a12db50738282faf40f97a02033c26f9e0a88f007377e333bece1de910ef34c77742bba529dca10ee0bc 22,decompress 0x29558f4a085a4cc0d24de6912f948367a3cdb51c3828d7af46397a2c03430d32178f50ba3785a3bc2cc0a159b50aaf485336c2858e13e2d09a6f 22,decompress 0x295d8f4a485a4ec0d25de691af948767a3edb51d3828dfaf46797a2e03430d6e17edb0bb5d85accc2ce0a15e3f0ab7b8536ec28e8a1398d09af4 22,decompress 0x33b6399c214cdb0266b79332be198d9ccbb6c658e032beb994e5cc980c4bc4125d5112dbf0961824ae29 16,decompress 0x54006e9f4bd4f0cca7525538eaa9b27b4d050a6529d300b6972c14b1869fc00a75d153a3569cde34e458a71835380b69bdce4dc27a6d50d3648c8f9aa 23,decompress 0x2a08374fe5ea7a6653b92a9cf554dd3da6a2853394e9885b4bd60a5ac327539d3a0529cdbc4e40d2710c5381c29be9b4dc4126dc15364668f82c 22,decompress 0x27f002b441b5a12f2cf33167494b37aa5989eacb141654a6b242d590b02c761907c5a8392d41b43a0c13905e1682a5c413aba0811d03ed481b94 22,decompress 0x107e7483ab441a3ea0cde105bd682a59413e8a0801d03b6681b4940a0da049790199880a4a403d52004f4ff8a07fa533fa169fc580fdb0c74b60 22,decompress 0x55606eaa4bd548ccaa12554eeaaa627b52850a9129d460b6a22c1509869fc00b49de5a4156d1c8b68cc5345c61a250ed0dd2684d0b41195a06facfcb5 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1380 : List ℕ := [decompress 0x2ab8375565eaa66655192aa7f555353da962854994ea385b51560a86c33491dda4700d1c1668c7cb45491a235ed0d7d684e3341b99a0270cfc30 22,decompress 0x56c06eb54bd5a0ccacd25564eaab127b58050abd29d5c0b6ad2c1561869fc00bcdaade6748f2e92795d5bc928de41e4f1d0778dc2bc58dde201ef0e1f 23,decompress 0x2b68375ae5ead26656792ab2f5558d3dac22855f94eae85b56d60ab2c33cd6f9e6288f2c73794333c9ce1e4110f1f4c78d42bc5529e2210f0cbc 22,decompress 0x58206ec04bd5f8ccaf92557aeaabc27b5d850ae929d720b6b82c15b9869fc00c3bd321d1b50e7028703d4378de1b0ef0d6f486936c3358e1962d0c66f 23,decompress 0x2c18376065eafe6657d92abdf555e53daee2857594eb985b5c560adec343bd6e1d63f0e782871b6c37d761b3330d77b8696ec33e8a1918d0c6f4 22,decompress 0x13f80135a0d9ac978d59986aa4a353d51a84f4d38a069a5334a169a4580d1b0c68841343511a0bf0cf98267a29 17,decompress 0x2a05634f9c2a782fd3a29a9c3654d908a6844d329ea987af4bbbea59de27fd153f3569f5e34f858a7b8353d0b69e5ce4f027a7750d3b48c8fdaa 22,decompress 0x2a0d634fdc2a7a2fd3b29a9cb654dd08a6a44d339ea98faf4bfbea5bde27f39d3f0529f5bc4f80d27b0c53d1c29e69b4f041277c153b4668fc2c 22,decompress 0xb46b15a0e12cf17d6714cb35b2598842cb225654f4b27d7591df2c7ef16345ab152d58943ac313961616b065c581ababf11d5f6d4af794 21,decompress 0x163674b16b45883eac3de1613d6b0659581e8abf01d5f366af74940b58a04709018be808a6402d9200420ff9127fa7a3fbeb9fcef8fdf7874f60 22,decompress 0x2ab563551c2aa42fd5029aa736553108a9444d489eaa37af513bea85de354de5a9956d488b6a2c5350c61a7ba4d39a169a32b4cdf5a5d0ed28b5 22,decompress 0x2abd63555c2aa62fd5129aa7b6553508a9644d499eaa3faf517bea87de3541dda9f00d48166a27cb50491a7afad39c669b7334c4e1a5b5ed2830 22,decompress 0x2b65635a9c2ad02fd6629ab236558908ac044d5e9eaae7af56bbeab1de3d8aadebf48f5a927abd5bd428de99e4f49077a3c2bd08dde781ef3a1f 22,decompress 0x2b6d635adc2ad22fd6729ab2b6558d08ac244d5f9eaaefaf56fbeab3de3d86f9eba88f58737aa333d4ce1e9910f4b4c7a342bd0529e7a10f38bc 22,decompress 0x2c1563601c2afc2fd7c29abd3655e108aec44d749eab97af5c3beaddde44636a22e99112378863bc42bd2208f51030287f36c3e58e1ee2d0f26f 22,decompress 0x2c1d63605c2afe2fd7d29abdb655e508aee44d759eab9faf5c7beadfde446c7e22eb71135d886ccc42dee20edb1038287f6ec3ee8a1e98d0f2f4 22,decompress 0x35b589ac708d58be6a8a6352d91a8420d391269a7a34beb9a4ef8d1f784d04126751132bf0989824c229 16,decompress 0x598a0ecb493650bbb2583d906dac730163191b15bdd88f86c3389613969fc00a89d1544356a1de350c58a85835420b6a0dce50427a8150d4048c901aa 23,decompress 0x2ccd0765e49b2a5dd93c1ec8b6d63d80b1ac8d8bdeec4fc361dc4b0bcb28939d44052a1dbc50c0d2850c5421c2a0e9b50441281c15404669002c 22,decompress 0x27f002b9a835cb24ae42ed71e0eb89805c3bdae0f856ff2cb61c45acdb2d36451245a88d2d44543a21c2d104b887c4e43daba1d11d0e6d486f94 22,decompress 0x11267488eb44443ea217ad104b287f7843de8a1d01d0e36686f4943541a199250c17685db642d83a156010a32284f7b425f0a117110872c75360 22,decompress 0x4fe005bfd06df6496f65db79c1dbbb6cdd5806e5bdb70f85b7322db5c46d7cb35fde5af156d748b6b8c535bc61ad50ed65d26b0d0b57195ab6fad54b5 23,decompress 0x1c0506dfa496f85db7ac1dbc36cdd9806e8c8b73dedb8fc2dbdc46d9cb35f1ddaf700d74166b87cb5b491ad35ed657d6b0e3357b99ab270d5430 22,decompress 0x5aea0ed64936a8bbb5183da66dad230168991b41bdd9ef86ce38966b969fc00be3aadf1748f86927c1d5bdf28def1e4f75077b9c2bdb8dded01ef661f 23,decompress 0x2d7d076b649b565dda9c1ed3b6d69580b46c8da1deecffc3675c4b37cb3e36f9f1288f84737c0333dfce1ef110f774c7b942bdb529ed210f64bc 22,decompress 0x5c4a0ee1493700bbb7adb5bb602dcb236df07b6dbddb4f86d93896c3969fc00c5136a2869913f0289d1bc4d1de260f512ef489536c4958e2462d11e6f 23,decompress 0x2e2d0770e49b825ddbfc1edf36d6f180b74c8db8deedafc36cdc4b63cb451c7e286b713f8289daec4d666266db12f7b8956ec49e8a2418d11ef4 22,decompress 0x13f80137b419bc924dd9766eb07372db1b8600dbb226db7b36bf09b4710d9f2c6c841363511b0bf0d79826ba29 17,decompress 0x2cc2dd65820b29ee592d9ac8465639c5b18f658ac0ec4201618d3b0950293d1549356a45e352058a8f835470b6a35ce51827a8b50d4548c905aa 22,decompress 0x2ccadd65c20b2bee593d9ac8c6563dc5b1af658bc0ec4a0161cd3b0b5029339d49052a45bc5200d28f0c5471c2a369b5184128bc15454669042c 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1410 : List ℕ := [decompress 0xb996e5ca102e4f7171eccb89c55c381ae04016fd40b792d5bb43adc1396de16b6a5c5b3abad834d6b88eb5a325ab16ad4da969bd8b4b94 21,decompress 0x16f568b747d5b9bc2db7ad6d4b2b67d15ae03ad5ce96a366b4b49434b72190810c7b885e3242db32157150a3d884f034248021134d0854075760 22,decompress 0x1bfadcdf4206f7ee379d99bbc64dd5c56e581b70401b73d8db4d36d75036ade5b4956da08b6cec5366c61b2ba4d91a16c632b62df5b0d0ed80b5 22,decompress 0x1c02dcdf8206f9ee37ad99bc464dd9c56e8f6373c0db8a00dbcd36d95036a1ddb4f00da0166ce7cb66491b2afad91c66c7733624e1b0b5ed8030 22,decompress 0x2d72dd6b020b55ee5a8d9ad3465691c5b44f65a0c0ecf201670d3b35503eeaadf6f48fb2927d7d5bea28df49e4fa1077cfc2be68ddf281ef921f 22,decompress 0x2d7add6b420b57ee5a9d9ad3c65695c5b46f65a1c0ecfa01674d3b37503ee6f9f6a88fb0737d6333eace1f4910fa34c7cf42be6529f2a10f90bc 22,decompress 0x2e22dd70820b81ee5bd8caddb8b6e5ecb6fb35b6c0eda2016c8d3b615045cd322d8f516a378b23bc58c0a2b9b515af48ab36c5458e29e2d14a6f 22,decompress 0x2e2add70c20b83ee5bfd9adf4656f1c5b74f65b8c0edaa016ccd3b635045cd6e2dedb16b5d8b2ccc58e0a2be3f15b7b8ab6ec54e8a2998d14af4 22,decompress 0x37ab71bc080ddfb86eb66373191b8714dbbd86db0336a801b434cd9d404e44127151137bf09b1824d629 16,decompress 0x4fe005885a2c3b33619cf30a6cd846a0c1ac8608f9b02aa9800a0bfbb75f8baa9dd154e356a6de353458a998354c0b6a5dce52c27a9550d4a48c909aa 23,decompress 0x188da2c3f3361bcf30b6cd84ea0c1ec860af9b03aa9808a0bffb75fabaa9d39d4e052a6dbc5340d2990c54c1c2a5e9b52c41295c154a4669082c 22,decompress 0x27f002beed15f599af9e797c366bdec85ecf9af5aa97a0a0bcfb75e4baaf1d411cc5a8e12d46f43a361391ae168d25c467aba3211d18ed48c394 22,decompress 0x11ce748e2b446e3ea36de11abd68d259467e8a3201d18b668c34945f68a2ee7916ea08b1b34576422a7cd14d548a33344e28226edd12aea75b60 22,decompress 0x5dab46ec66775b9eba8d9dd2d42e8591739f3b99555ca142e476f719759fc00b8bde5c5156e248b710c5387c61c350ee15d2708d0b83195c16fae04b5 23,decompress 0x2edda376733bafcf5d56cee9ea1746c8b9ef9dcdaaae58a1727b7b8ebab8b1ddc5700e24167107cb87491c335ee157d708e3383b99c1270e0430 22,decompress 0x5f0b46f76677b39ebd4d9de8d42f3591791f3bc5555e0142ef76f771759fc00bf9aadfc748fde927edd5bf528dfa1e4fcd077e5c2bf18ddf801efbe1f 23,decompress 0x2f8da37bf33bdbcf5eb6cef4ea179ec8bcaf9de3aaaf08a177fb7bbababf96f9fc288fdc737ec333f5ce1fa110fcf4c7e542bf1529f8210fbcbc 22,decompress 0x606b470266780b9ec00d9dfed42fe5917e9f3bf1555f6142fa76f7c9759fc00c6736a33699197028c91bc631de310f5186f48c136c5f58e2f62d1766f 23,decompress 0x303da381733c07cf6016ceffea17f6c8bf6f9df9aaafb8a17d7b7be6bac67c7e336b7197828c9aec63666316db1877b8c16ec5fe8a2f18d176f4 22,decompress 0x13f80139b689ccccce5f3c729b3393a81c8b20e3be671aaa38a281c4edce1aea70841383511c0bf0df9826fa29 17,decompress 0x188346c39ea6180330ab05842c8c1ba66090130265980546bf84b5f93d2a7d1553356a95e354858aa3835510b6a85ce54027a9f50d4f48c90daa 22,decompress 0x188b46c3dea61a0330bb0584ac8c1fa660b0130365980d46bfc4b5fb3d2a739d53052a95bc5480d2a30c5511c2a869b5404129fc154f46690c2c 22,decompress 0xbeda35f4f52f90197c582bdfa65ed012f56597a546bcc4b5e53d2f15917845abbd2d5dd43aed13976616bae5c5d5abae911d746d4b9f94 21,decompress 0x178674bbeb45dc3eaedde1763d6bae595d5e8ae901d74366b9f4945ed1a2e01916ac88b2c1457d322a80914b2c8a1ea44f51a2612d12cf475f60 22,decompress 0x2ed347761eabac035d4b06e92c9743a6b9d015cc65ae55477204bb8d3d396de5ca956e508b726c5392c61c8ba4e41a171e32b8edf5c6d0ee30b5 22,decompress 0x2edb47765eabae035d5b06e9ac9747a6b9f015cd65ae5d477244bb8f3d3961ddcaf00e50167267cb92491c8afae41c671f7338e4e1c6b5ee3030 22,decompress 0x2f83477b9eabd8035eab06f42c979ba6bc9015e265af05477784bbb93d404aae01f4900a92803d5c0028dff9e4ff9077fbc2bfc8ddfd81efea1f 22,decompress 0x2f8b477bdeabda035ebb06f4ac979fa6bcb015e365af0d4777c4bbbb3d4046fa01a890087380233400ce1ff910ffb4c7fb42bfc529fda10fe8bc 22,decompress 0x303347811eac0403600b06ff2c97f3a6bf5015f865afb5477d04bbe53d472d32388f51c2378de3bc6ec0a369b51b2f48d736c6a58e34e2d1a26f 22,decompress 0x303b47815eac0603601b06ffac97f7a6bf7015f965afbd477d44bbe73d472d6e38edb1c35d8deccc6ee0a36e3f1b37b8d76ec6ae8a3498d1a2f4 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1440 : List ℕ := [decompress 0x39ad19cc7a8e580c72ac1392b21c8e98e3c047199638b519c412ce1cf44f84127b5113cbf09d9824ea29 16,decompress 0x13f8012219f90f52487772434d8219a290b6ac853c64266f21058907834830b6415ce2082790350c8148c405aa 17,decompress 0x2187390b0a4853784201a20e1890638482d3641082207829028cc808584033f1fea48fe9bc7ef723f0d8 16,decompress 0x9fc00925cfc9229248e6f245dc9213609045a47d2d23d4391d1388e61646e5c235ab91911c8c6d445f94 16,decompress 0x2419d11fad08f0fa47778238f591b9648d7a246407230d9917d248b67e4554922937913ee4891b044760 16,decompress 0x13f8012bb9f95c524adcde56bb92b26c158de4ab9565588b2aac5154a1ca9ba4549a12a232950c60a7efa538b5 17,decompress 0x2b03b957e00ab02c554f92a8d79535f4a938c546e62a09214f4e0a706050f3f284a49419bca07724fcd8 16,decompress 0x13f8012db9f96c524b5cde5abb92d26c168e90b3d2459bab2ca519643c8b1a0e58b852c3559608dcaf81e57a1f 17,decompress 0x2d0a21671ccb30cc597382c844163d30b150a585be2c0a515f420af1785233f28ea49469bca2f72510d8 16,decompress 0x13f8012fb9f97c524bdcde5e8d82f26d178d30bbe045dbb92ea3d1748dcb98ee5caf42e33697058cb7e2c5ba6f 17,decompress 0x2f38f978d6cbbf045d76d2e9ae973664b96f65c6dd2e1d116f318b75e85373f298a494b9bca5772524d8 16,decompress 0x4fe0047de7e3e9491f3378f8ee47b9b03d8411eb510f4bf0799823ca29 11,decompress 0x4ff00643153211c2905604817a23fe691f7a58f669c79b0e3bdbd1d6a98e79224d305262e892fef495f5a4925d2431291f9e48c1c2458552267e8e882 23,decompress 0x2443d121ca990ae1483b02406691fba58f869c7ab0e3c5bd1daa98e99224dae52600a92e454959a2495252441291d0248cdaa457192237a8eb88 22,decompress 0x27f802af1e857654abab015cf4aae0d356f61ab6b795ad52ad324560e12a9cd0f6ed67b0f93d6cd9eacd0f486a7a1553cf841e6354f2ea87937d 22,decompress 0xf6fb47b1ec3d62f9ea530f4b787a15f3ce021e6054f2cd4793403c6f41e22a4f0b84782c03bf9a1dee94ee9a6772c33b76f1daaa4ece4873aa2 22,decompress 0x4ff0064ebd126ca9932e1497b024ae6924fa592269c8fb0e46dbd22ea99139231d4cd8e5e0c6e626342bb192d18c5c6c5dad62d6c315ba18a5a0c4e10 23,decompress 0x24f3d1270a9934e1498b024b669253a592469c90b0e475bd232a99159231d55d8e6d0c6f62634a4b198358c3fec5cdf62c593153c58a28ac4c65 22,decompress 0x4ff00659bd12c4a995ee14adb0255e692a4d394f61ca5b7a5174b286a993f923a1331d05ece7e6473cc239df85ce518e6f9e735e3399375cc0cae5e59 23,decompress 0x25a3d12c8a9960e14aeb02566692a8d395161ca6b7a5274b28ea9941923a1c79d0428e7ec173c6ab9d5cdce5dce6e3a734e2b99d31cc2dae5c41 22,decompress 0x4ff00664bd131ca998ae14c3b0260e692ffa597a69cbbb0e5cdbd2dea996b9240f1060759703646818fa40bf6a052d3025fb810adc07af60347301454 23,decompress 0x2653d1320a998ce14c4b0261669303a597c69cbcb0e5d5bd2e2a996d9240f6b207515037dc819b0c0b8ce051050243981023407c7e0360701532 22,decompress 0x13fc0131af418c2a4c5b8462ac03139a188e94c39a661ac330b6f184aa4c1e48608ca302e8180f94bfcdc5fbb1 17,decompress 0x2432d9212aa90541c81cd23fbd51f4cf8f783c79e123bee91d6348e778a573052b2e8957ef4a9f5a536252912e9479e4a01c24f8552767e8ec82 22,decompress 0x24466921d6c90b55483a0e403d51f8cf8f983c7ae123c6e91da348e978a57ae52b00a956454a99a25382529292945024a0daa4f7192737a8ef88 22,decompress 0xaf334576b62baa0d5c99eae30756fc22b6dd15ac68ad2f1567b5ab23e558b36ac2aa55e1aaae55556e10ab0d5557aa2aacd154bd4aa37d 21,decompress 0x159fb4ac9ec5622faaf6f1572beab4045580aaab9a955298aa3403c79a1e25b0f0d54782833bef51de33ceee0e773843b7ba1da8d0ecde273ea2 22,decompress 0x24ee6926d6c93355497a0e4abd524ccf92383c8fe1246ee922e3491378b284cd93de0c9a6264a2bb242d191b5ac8ad864374320b418fdc6c7a10 22,decompress 0x24f6692716c93555498a0e4b3d5250cf92583c90e12476e92323491578b2855d93ed0c9b6264aa4b24835919bec88b264278b205158fbfec7865 22,decompress 0x259e692c56c95f554ada0e55bd52a70794fc24a5dd25119f2863493f78bac331d5deceaa64752c23a8f85d3d18e9b9e74be33a4375d18cae8a59 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1470 : List ℕ := [decompress 0x25a6692c96c961554aea0e563d52ab07951c24a6dd25219f28e3494178bacc79d5c28eaac17526aba85cdd3ddce9a3a74ae2ba4d31d1adae8841 22,decompress 0x264e6931d6c98b554c3a0e60bd52fccf97b83cbbe125cee92de3496b78c1a1060cc8d061f482fed4165a60ad97051fb826adc12af608c7304054 22,decompress 0x2656693216c98d554c4a0e613d5300cf97d83cbce125d6e92e23496d78c1a6b20cfb90636182f19c1620a0ad150503982623412c7e08e0704132 22,decompress 0x31b9a18c5b0c5d5462a83312f518833cc3e0e61b8430bba1848d0c1de24a8ca252e8128f9493cdc49bb1 16,decompress 0x4ff006702b137e899bbddcdbf426d1fd35d609aa304d374a67f9f33bbc99847261305302e897fef4bdf5a5d6252e12e96f9e4b41c2598552c67e8f082 23,decompress 0x270ab137bbb9b9e84d9ef26c2c1358609a8e94d2f3e68d13340fe99a47261ae53000a97e454bd9a25d8252e29296d024b4daa597192c37a8f388 22,decompress 0x3122b188e89c45dde21f43101fd87fbcc3cb061d1830e3a586fcfc34476173e70ab3784f34c221ae1055707e11834d5c17b5e09d527f8027e77d 22,decompress 0x30bbd98545fc26a66116f3082bf83c04c1a0ae0bf6b04cd47e7403f1449f7eecfb1fc7d7bc3e8ac1f3580f97a07c4603e0e91eff3cf711c742a2 22,decompress 0x4ff0067c2b13de899ebddcf2f42789fd3bfbc9dab04ea74a73f9f390609c6473334cd995e0cc6626602bb2f2d1975c6cb5ad6596c32bba1955a0ca610 23,decompress 0x27b7773d3d09e67f4f0ef2772c13b0609d6e94e9f3e745133988e9caac33355d996d0cc762660a4b2f835973fecb4df6585932b3c59528aca465 22,decompress 0x51456289513443bba1de850c3fa8577942160a0c3050474a8179f4008e9fe00bb7331db5eced664768c23b3f85d9518ec79e761e33af375d70caeb659 23,decompress 0x28aab144e89a23ddd0ff42869fd42fbca12b050718282ba540fcfa02473b7c79db428ed6c17686abb35cdd95dcec63a760e2bafd31d72daeb441 22,decompress 0x52a5629451349bbba49e85223fa9077947960a383051a74a8c79f4588e9fe00c251061259708e46844fa421f6a102d307d5b83d5ec1d7ee0e47306c54 23,decompress 0x295ab14a689a4fddd25f42919fd487bca3eb051d1828dba5467cfa2e474256b21251508fdc845b0c218ce1010507c4683d8fc1d0e60e60706d32 22,decompress 0x13fc0133aac19ca24cdf7666bd03327f198ef0cbac06586032ae9194f3cc991c648ca322e8190f94c7cdc63bb1 17,decompress 0x27072737f8e9bac8cdb5ca6d78535e9d9ab7a4d37fe67ba733ba8998b726b305352e89a7ef4d1f5a676253312e9979e4c81c2638553167e8f482 22,decompress 0x270f27379919b8b94d9ea26c53b35af49a8ffcd274e68f1d343c299ab726bae53500a9a6454d19a26782533292995024c8daa637193137a8f788 22,decompress 0x189393c47c762264710ae5883c2c3fd461ea770ede9871ffc36e9e1a5bb0ced7860f9c2ccde14cd30906b838d5c19aa60ac23042aa7eb7d 21,decompress 0x30cfb5861ecc2c2fe145330937983815c193560a013042be7eb403f1c71f7644fb7847d7a83e9c99f3a74f92e47c6f43e0ff9ef74cf72dc746a2 22,decompress 0x27c7273df8e9eac8cf25ca78f853bfa89db4ecea7fe73ba7392f49c6b733e4cd9ede0cf2626762bb3a2d19cb5ace2d866f74336b419adc6cd210 22,decompress 0x27b3233d1729e7e14f0ea27753b3b2f49d6ffce974e7471d3996e9cbc9b3e55d9eed0cf362676a4b3a8359c9bece0b266e78b365159abfecd065 22,decompress 0x28a72744b8ea20c8d0e5ca8678542ba8a114ed06bd2823ff409d3a00b73c2331e0decf026477ec23bef85ded18ef39e777e33ba375dc8caee259 22,decompress 0x28af2744f8ea22c8d0f5ca86f8542fa8a134ed07bd282bff40dd3a02b73c2c79e0c28f02c177e6abbe5cddeddcef23a776e2bbad31dcadaee041 22,decompress 0x2957274a38ea4cc8d245ca91785483a8a3d4ed1cbd28d3ff461d3a2cb7430b2e17be90bbda85ab4c2c91a158830a9fb852adc28af613c7309854 22,decompress 0x295f274a78ea4ec8d255ca91f85487a8a3f4ed1dbd28dbff465d3a2eb7430a2a17ec30ba3385a4142cf7215b590a83985223428c7e13e0709932 22,decompress 0x33bc999ce38cdb2266972333e1198ea0cbd3a65af432aff99474cc9adc4bcca25ce812df94964dc4afb1 16,decompress 0x5402169f1614f109a74275387969b5c14d1caa65efd308b29720b4b2d89fe00a753053a2e89cfef4e5f5a716253812e9bf9e4dc1c26d8553667e8f882 23,decompress 0x2a090b4fcb0a7a84d3b13a9cbcb4dee0a6ae5533f7e98c594bd05a5b6c275ae53a00a9ce454e59a271825382929bd024dcdaa6d7193637a8fb88 22,decompress 0x27f802b44855a0582cf4256709cb35e5599702cb729657beb262c59082ac7b6107ed6838f941acda0ccd10586a829554138420835503ea881b7d 22,decompress 0x107fb4839ec41a2fa0c53105b788295f4120220805503cd481b4040a42a042c101a128084e402f2a00b80ffb947fbdf3fb161fc414fddb074aa2 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1500 : List ℕ := [decompress 0x556216aa16154909aa02754e796a65c1529caa91efd468b2a220b50ad89fe00b494cda45e0d1e6268c2bb452d1a25c6d0dad6856c341ba1a05a0cfe10 23,decompress 0x2ab90b554b0aa684d5113aa7bcb536e0a96e5549f7ea3c5951505a876c34955da46d0d1f6268ca4b45835a23fed0cdf684593413c5a028acfc65 22,decompress 0x56c216b51615a109acc27564796b15c1581caabdefd5c8b2ad20b562d89fe00bcd331e65ecf2e64794c23c9f85e4518f1f9e78de33c5375e20caf0e59 23,decompress 0x2b690b5acb0ad284d6713ab2bcb58ee0ac2e555ff7eaec5956d05ab36c3cdc79e6428f2ec17946abc95cde45dcf1e3a78ce2bc5d31e22daf0c41 22,decompress 0x582216c01615f909af82757a796bc5c15d9caae9efd728b2b820b5bad89fe00c3bb2e1d0830e646870fa437f6a1b2d30d5fb868adc33af6194730c454 23,decompress 0x2c190b604b0afe84d7d13abdbcb5e6e0aeee5575f7eb9c595c505adf6c43ba2a1d3590e7dc871b0c378ce1b1050d43986823433c7e196070c532 22,decompress 0x13fc0135a429ac2c0d5a126a84e352f29a8b80d3b9469bdf34b161a4414d1db0688ca342e81a0f94cfcdc67bb1 17,decompress 0x2a00894fb3ea7822d3a7229c2ef4d805a69ae5328aa982934bae3a5940a7f3053f2e89f7ef4f9f5a7b6253d12e9e79e4f01c2778553b67e8fc82 22,decompress 0x2a08894ff3ea7a22d3b7229caef4dc05a6bae5338aa98a934bee3a5b40a7fae53f00a9f6454f99a27b8253d2929e5024f0daa777193b37a8ff88 22,decompress 0xb44445a19f2cf11567390b357759802acbd7165454b254959171ac7a05636d6b14f9588cdac3cd16106ab0555581842bf3555f6a8af77d 21,decompress 0x1637b4b15ec5882fac353161378b055f580022bf0555f4d4af74040a22204cf90188a809c8402bba00014ffeb87fa2a3faa49fcb8cfdd0274ea2 22,decompress 0x2ab0895533eaa422d50722a72ef53005a95ae5488aaa3293512e3a8540b544cda9de0d4a626a22bb502d1a7b5ad3ad869b7434cb41a5dc6d2a10 22,decompress 0x2ab8895573eaa622d51722a7aef53405a97ae5498aaa3a93516e3a8740b5455da9ed0d4b626a2a4b50835a79bed38b269a78b4c515a5bfed2865 22,decompress 0x2b60895ab3ead022d66722b22ef58805ac1ae55e8aaae29356ae3ab140bd8331ebdecf5a647aac23d4f85e9d18f4b9e7a3e33d0375e78caf3a59 22,decompress 0x2b68895af3ead222d67722b2aef58c05ac3ae55f8aaaea9356ee3ab340bd8c79ebc28f5ac17aa6abd45cde9ddcf4a3a7a2e2bd0d31e7adaf3841 22,decompress 0x2c10896033eafc22d7c722bd2ef5e005aedae5748aab92935c2e3add40c4610622d97113da886b4c427ee20be91024687eadc3eaf61ec730f054 22,decompress 0x2c18896073eafe22d7d722bdaef5e405aefae5758aab9a935c6e3adf40c466b222d1511233886414420e620ec3103dc87e2343ec7e1ee070f132 22,decompress 0x35a221accf8d588a6a9c8352bb9a8014d3eb869a2a34aa49a4b8cd1d024d0ca266e8132f9498cdc4c3b1 16,decompress 0x598cfecb2ff650c1b2511590966c741f630d0b158ed88e92c365d613369fe00a89305442e8a1fef50df5a856254212ea0f9e5041c2818554067e90082 23,decompress 0x2cce7f65d7fb2a60d9388ac8cb363e0fb1a6858bc76c4f4961f2eb0b9b289ae54400aa1e4550d9a28582542292a0d02504daa817194037a90388 22,decompress 0x27f802b9b3f5cabfae430571c44b8a0f5c38eae0e916fe6cb632e5ad2cad3341126d688cf9444cda210d5102aa87f3443d8421d3550e6a886f7d 22,decompress 0x1127b488dec4442fa216f1102be87d4c43c0221d0550e4d486f404359fa195fd0c18285e5942d1121583d0a1a084f1d425d2211cb90866c752a2 22,decompress 0x4ff005bfe7edf57f6f660b79889bbcb2dd60f6e58eb70e91b71a0db72e6d79b35f4cdaf5e0d76626b82bb5b2d1ad5c6d65ad6b16c357ba1ab5a0d5610 23,decompress 0x1c067edf97f6f860b7a889bc4b2dda0f6e868373c75b8f48dbf2e6d99b35f55daf6d0d77626b8a4b5b835ad3fed64df6b0593573c5ab28ad5465 22,decompress 0x5aecfed62ff6a8c1b51115a6966d241f688d0b418ed9ee92ce65d66b369fe00be3331f15ecf86647c0c23dff85ef518f779e7b9e33db375ed0caf6659 23,decompress 0x2d7e7f6b57fb5660da988ad3cb36960fb46685a1c76cff496772eb379b3e3c79f1428f86c17c06abdf5cdef5dcf763a7b8e2bdbd31ed2daf6441 22,decompress 0x5c4cfee12ff700c1b7b2cdbb83edc9a16de22b6d8edb4e92d965d6c3369fe00c511062859713e4689ded44d5a6263e912dfb894adc49af62447311c54 23,decompress 0x2e2e7f70d7fb8260dbf88adf4b36f20fb74685b8c76daf496cf2eb639b4516b22851513fdc89d19c4d20a266c312c3989423449c7e2460711d32 22,decompress 0x13fc0137b9f9bc5fcdd9826ea223732c9b883cdb9a06db1d36bd21b4cb8d9e6c6c8ca362e81b0f94d7cdc6bbb1 17,decompress 0x2cc165659acb2941592f96c854f63b23b19f458a806c41bf6183fb097c293305492e8a47ef521f5a8f6254712ea379e5181c28b8554567e90482 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1530 : List ℕ := [decompress 0x2cc96565dacb2b41593f96c8d4f63f23b1bf458b806c49bf61c3fb0b7c293ae54900aa46455219a28f82547292a3502518daa8b7194537a90788 22,decompress 0xb98b25cad62e4a0971fcab8b235c300ae037d6fdf0b78f95bacdadccd16d86ab69555b3842d80fd6b9aab5aa75abb5ad4d5169fd0b4b7d 21,decompress 0x16f3d8b745f5b8a62db6f16d2beb64045ae0aad5f696a4d4b4b40434592196b10c50485ea742df2a15c8d0a7d084e014246fa110fd085f0756a2 22,decompress 0x1bf964df5ac6f741379f95bbd4edd7236e500b7037db77d0db43f6d77c36a4cdb4de0da2626ce2bb662d1b2b5ad92d86c774362b41b0dc6d8210 22,decompress 0x1c0164df9ac6f94137af95bc54eddb236e9f4373805b89bedbc3f6d97c36a55db4ed0da3626cea4b66835b29bed90b26c678b62515b0bfed8065 22,decompress 0x2d71656b1acb55415a8f96d354f69323b45f45a0806cf1bf6703fb357c3ee331f6decfb2647d6c23eaf85f4d18fa39e7cfe33e6375f28caf9259 22,decompress 0x2d79656b5acb57415a9f96d3d4f69723b47f45a1806cf9bf6743fb377c3eec79f6c28fb2c17d66abea5cdf4ddcfa23a7cee2be6d31f2adaf9041 22,decompress 0x2e2165709acb81415bda9edde476e7e8b6ff2db6806da1bf6c83fb617c45cb2e2dbe916bda8b2b4c5891a2b883159fb8aaadc54af629c7314854 22,decompress 0x2e296570dacb83415bff96df54f6f323b75f45b8806da9bf6cc3fb637c45ca2a2dec316a338b241458f722bb59158398aa23454c7e29e0714932 22,decompress 0x37a591bc6b0ddd046ebe5373539b8c8cdbfd06da0136a6f9b40fcd9df04e4ca270e8137f949b4dc4d7b1 16,decompress 0x4ff00588040c39706187d30a8058413ec192b608c1b02e8d80762bf91a5f83029d3054e2e8a6fef535f5a996254c12ea5f9e52c1c2958554a67e90882 23,decompress 0x188840c3d7061a7d30b8058493ec1d2b60ac1b03e8d80f62bfd1a5fa3029dae54e00aa6e455359a2998254c292a5d0252cdaa957194a37a90b88 22,decompress 0x27f802bec205f4b82f93e97c402bdd2b5ecc1af5e8d7a762bcd1a5e4302f127d1ced68e0f946ecda36cd11a86a8d1554678423235518ea88c37d 22,decompress 0x11cfb48e1ec46e2fa365311ab788d15f4660223205518cd48c34045e1022e3e91693e8b20145695a2a60d14f468a17044fd8a26469128c075aa2 22,decompress 0x5da082ec2e1758faba900dd227ee825773983b99d1dcaec6e4235718609fe00b8b4cdc55e0e26627102bb872d1c35c6e15ad7096c383ba1c15a0e0610 23,decompress 0x2ed84176570bae7d5d5806e993f7452bb9ec1dcde8ee5f637251ab8e3038b55dc56d0e2762710a4b87835c33fee14df708593833c5c128ae0465 22,decompress 0x5f0082f72e17b0fabd500de827ef325779183bc5d1de0ec6ef235770609fe00bf9331fc5ecfde647ecc23f5f85fa518fcf9e7e5e33f1375f80cafbe59 23,decompress 0x2f88417bd70bda7d5eb806f493f79d2bbcac1de3e8ef0f6377d1abba303f9c79fc428fdec17ec6abf55cdfa5dcfce3a7e4e2bf1d31f82dafbc41 22,decompress 0x606083022e1808fac0100dfe27efe2577e983bf1d1df6ec6fa2357c8609fe00c6710633597196468c9ed4635a6313e9185fb8c0adc5faf62f47317454 23,decompress 0x30384181570c067d601806ff93f7f52bbf6c1df9e8efbf637d51abe6304676b233515197dc8c919c6320a316c3184398c02345fc7e2f60717532 22,decompress 0x13fc0139a101cc5c0e59f472a013924f9c84ace3b0671ba338bd89c4468e18c0708ca382e81c0f94dfcdc6fbb1 17,decompress 0x188404c3a4f6189530ae158427ec18d060906302a0d803aabf96e5f97caa7305532e8a97ef549f5aa36255112ea879e5401c29f8554f67e90c82 22,decompress 0x188c04c3e4f61a9530be1584a7ec1cd060b06303a0d80baabfd6e5fb7caa7ae55300aa96455499a2a382551292a8502540daa9f7194f37a90f88 22,decompress 0xbee025f527af94a97c70abdcd05ed062f5a0d7a3aabcd6e5e57caf14fd786d6bbcf95dccdaedcd17606abad555d5842e9355746a8b9f7d 21,decompress 0x1787b4bbdec5dc2faed53176378bad5f5d4022e9055744d4b9f4045f0122e4a916a7e8b3854566822a83114d068a24f44eeaa265b912df275ea2 22,decompress 0x2ed4057624fbac955d4e16e927f740d0b9d065cca0ee53ab7216eb8d7cb964cdcade0e52627262bb922d1c8b5ae42d871f7438eb41c6dc6e3210 22,decompress 0x2edc057664fbae955d5e16e9a7f744d0b9f065cda0ee5bab7256eb8f7cb9655dcaed0e5362726a4b92835c89bee40b271e78b8e515c6bfee3065 22,decompress 0x2f84057ba4fbd8955eae16f427f798d0bc9065e2a0ef03ab7796ebb97cc0433201ded00a64802c2400f85ffd18ffb9e7fbe33fc375fd8cafea59 22,decompress 0x2f8c057be4fbda955ebe16f4a7f79cd0bcb065e3a0ef0bab77d6ebbb7cc04c7a01c2900ac18026ac005cdffddcffa3a7fae2bfcd31fdadafe841 22,decompress 0x3034058124fc0495600e16ff27f7f0d0bf5065f8a0efb3ab7d16ebe57cc72b2e38be91c3da8deb4c6e91a368831b1fb8d6adc6aaf634c731a054 22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rows1560 : List ℕ := [decompress 0x303c058164fc0695601e16ffa7f7f4d0bf7065f9a0efbbab7d56ebe77cc72a2a38ec31c2338de4146ef7236b591b0398d62346ac7e34e071a132 22,decompress 0x39b011cc93ce5a5472b853929f9c8340e3c1871a8338aea9c45b8e1df24f8ca27ae813cf949dcdc4ebb1 16,decompress 0x13fc012217a10f560871b0436e32186090b5d0857de4262f211f59076248312e4179e2081c1038548167e40482 17,decompress 0x2195c90b0148548a4233420f0490652482a04411b5206e31026f480f10402f41feac0fe8bc7e9b03f2e3 16,decompress 0x9fe00925bd0922b048e2f2446c121b8c906d647cf923ccd91dcd08e06a46d55235841193548c6a845f7d 16,decompress 0x241ed11f7b08f0be4754c238de11b57c8d0084641523135117d008b5e84555822917913360895c6446a2 16,decompress 0x13fc012bb7a15c560adc5e568d82b3719584ccabde055a622aa2b954b8ca9b5a54ad82a3741502d0a7da053a10 17,decompress 0x2b0ab957da0ab6c4555492a8ff95337ca9164544f12a10694f514a70ca50ef4284ac1418bca01b04fee3 16,decompress 0x13fc012db7a16c560b5c5e5a8d82d371968bd8b3cc8599842cbf0964a30b1f3c58bc62c266160374af8ca57a59 17,decompress 0x2d10a167b04b31aa595732c9771638e8b138a5871e2c1a615f5b4af082522f428eac1468bca29b0512e3 16,decompress 0x13fc012fb7a17c560bdc5e5eae32f220978b2cbbc8c5d8d82eafa174f68b9ad25c9fb2e2ad970af4b7c725b854 17,decompress 0x2f2d6178a28bbfb85d7612e919973208b90725c4462e18f96fc0cb7264536f4298ac14b8bca51b0526e3 16,decompress 0x4ff0047dde83e9581f3178f83607bdc63d8ca1eae80f4f9479cdc3cbb1 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def results : Array ℕ := eval% ((candidate 1573 (rows0 ++ rows30 ++ rows60 ++ rows90 ++ rows120 ++ rows150 ++ rows180 ++ rows210 ++ rows240 ++ rows270 ++ rows300 ++ rows330 ++ rows360 ++ rows390 ++ rows420 ++ rows450 ++ rows480 ++ rows510 ++ rows540 ++ rows570 ++ rows600 ++ rows630 ++ rows660 ++ rows690 ++ rows720 ++ rows750 ++ rows780 ++ rows810 ++ rows840 ++ rows870 ++ rows900 ++ rows930 ++ rows960 ++ rows990 ++ rows1020 ++ rows1050 ++ rows1080 ++ rows1110 ++ rows1140 ++ rows1170 ++ rows1200 ++ rows1230 ++ rows1260 ++ rows1290 ++ rows1320 ++ rows1350 ++ rows1380 ++ rows1410 ++ rows1440 ++ rows1470 ++ rows1500 ++ rows1530 ++ rows1560)).map (repack 1573))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block0 (i : ℕ) : ℕ := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then (eval% (results[227]?.getD 0)) else (eval% (results[0]?.getD 0))) else (if i < 3 then (eval% (results[472]?.getD 0)) else (eval% (results[786]?.getD 0)))) else (if i < 6 then (if i < 5 then (eval% (results[1227]?.getD 0)) else (eval% (results[1250]?.getD 0))) else (if i < 7 then (eval% (results[1273]?.getD 0)) else (eval% (results[1274]?.getD 0))))) else (if i < 12 then (if i < 10 then (if i < 9 then (eval% (results[1275]?.getD 0)) else (eval% (results[1276]?.getD 0))) else (if i < 11 then (eval% (results[1277]?.getD 0)) else (eval% (results[1278]?.getD 0)))) else (if i < 14 then (if i < 13 then (eval% (results[1279]?.getD 0)) else (eval% (results[125]?.getD 0))) else (if i < 15 then (eval% (results[137]?.getD 0)) else (eval% (results[149]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block16 (i : ℕ) : ℕ := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then (eval% (results[161]?.getD 0)) else (eval% (results[173]?.getD 0))) else (if i < 19 then (eval% (results[185]?.getD 0)) else (eval% (results[197]?.getD 0)))) else (if i < 22 then (if i < 21 then (eval% (results[209]?.getD 0)) else (eval% (results[225]?.getD 0))) else (if i < 23 then (eval% (results[239]?.getD 0)) else 0))) else (if i < 28 then (if i < 26 then (if i < 25 then (eval% (results[1]?.getD 0)) else (eval% (results[2]?.getD 0))) else (if i < 27 then (eval% (results[3]?.getD 0)) else (eval% (results[4]?.getD 0)))) else (if i < 30 then (if i < 29 then (eval% (results[5]?.getD 0)) else (eval% (results[6]?.getD 0))) else (if i < 31 then (eval% (results[7]?.getD 0)) else (eval% (results[8]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block32 (i : ℕ) : ℕ := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then (eval% (results[9]?.getD 0)) else (eval% (results[10]?.getD 0))) else (if i < 35 then (eval% (results[11]?.getD 0)) else (eval% (results[12]?.getD 0)))) else (if i < 38 then (if i < 37 then (eval% (results[13]?.getD 0)) else (eval% (results[14]?.getD 0))) else (if i < 39 then (eval% (results[15]?.getD 0)) else (eval% (results[16]?.getD 0))))) else (if i < 44 then (if i < 42 then (if i < 41 then (eval% (results[17]?.getD 0)) else (eval% (results[18]?.getD 0))) else (if i < 43 then (eval% (results[19]?.getD 0)) else (eval% (results[20]?.getD 0)))) else (if i < 46 then (if i < 45 then (eval% (results[21]?.getD 0)) else (eval% (results[22]?.getD 0))) else (if i < 47 then (eval% (results[23]?.getD 0)) else (eval% (results[24]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block48 (i : ℕ) : ℕ := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then (eval% (results[25]?.getD 0)) else (eval% (results[26]?.getD 0))) else (if i < 51 then (eval% (results[27]?.getD 0)) else (eval% (results[28]?.getD 0)))) else (if i < 54 then (if i < 53 then (eval% (results[29]?.getD 0)) else (eval% (results[30]?.getD 0))) else (if i < 55 then (eval% (results[31]?.getD 0)) else (eval% (results[32]?.getD 0))))) else (if i < 60 then (if i < 58 then (if i < 57 then (eval% (results[33]?.getD 0)) else (eval% (results[34]?.getD 0))) else (if i < 59 then (eval% (results[35]?.getD 0)) else (eval% (results[36]?.getD 0)))) else (if i < 62 then (if i < 61 then (eval% (results[37]?.getD 0)) else (eval% (results[38]?.getD 0))) else (if i < 63 then (eval% (results[39]?.getD 0)) else (eval% (results[40]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block64 (i : ℕ) : ℕ := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then (eval% (results[41]?.getD 0)) else (eval% (results[42]?.getD 0))) else (if i < 67 then (eval% (results[43]?.getD 0)) else (eval% (results[44]?.getD 0)))) else (if i < 70 then (if i < 69 then (eval% (results[45]?.getD 0)) else (eval% (results[46]?.getD 0))) else (if i < 71 then (eval% (results[47]?.getD 0)) else (eval% (results[48]?.getD 0))))) else (if i < 76 then (if i < 74 then (if i < 73 then (eval% (results[49]?.getD 0)) else (eval% (results[50]?.getD 0))) else (if i < 75 then (eval% (results[51]?.getD 0)) else (eval% (results[52]?.getD 0)))) else (if i < 78 then (if i < 77 then (eval% (results[53]?.getD 0)) else (eval% (results[54]?.getD 0))) else (if i < 79 then (eval% (results[55]?.getD 0)) else (eval% (results[56]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block80 (i : ℕ) : ℕ := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then (eval% (results[57]?.getD 0)) else (eval% (results[58]?.getD 0))) else (if i < 83 then (eval% (results[59]?.getD 0)) else (eval% (results[60]?.getD 0)))) else (if i < 86 then (if i < 85 then (eval% (results[61]?.getD 0)) else (eval% (results[62]?.getD 0))) else (if i < 87 then (eval% (results[63]?.getD 0)) else (eval% (results[64]?.getD 0))))) else (if i < 92 then (if i < 90 then (if i < 89 then (eval% (results[65]?.getD 0)) else (eval% (results[66]?.getD 0))) else (if i < 91 then (eval% (results[67]?.getD 0)) else (eval% (results[68]?.getD 0)))) else (if i < 94 then (if i < 93 then (eval% (results[69]?.getD 0)) else (eval% (results[70]?.getD 0))) else (if i < 95 then (eval% (results[71]?.getD 0)) else (eval% (results[72]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block96 (i : ℕ) : ℕ := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then (eval% (results[73]?.getD 0)) else (eval% (results[74]?.getD 0))) else (if i < 99 then (eval% (results[75]?.getD 0)) else (eval% (results[76]?.getD 0)))) else (if i < 102 then (if i < 101 then (eval% (results[77]?.getD 0)) else (eval% (results[78]?.getD 0))) else (if i < 103 then (eval% (results[79]?.getD 0)) else (eval% (results[80]?.getD 0))))) else (if i < 108 then (if i < 106 then (if i < 105 then (eval% (results[81]?.getD 0)) else (eval% (results[82]?.getD 0))) else (if i < 107 then (eval% (results[83]?.getD 0)) else (eval% (results[84]?.getD 0)))) else (if i < 110 then (if i < 109 then (eval% (results[85]?.getD 0)) else (eval% (results[86]?.getD 0))) else (if i < 111 then (eval% (results[87]?.getD 0)) else (eval% (results[88]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block112 (i : ℕ) : ℕ := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then (eval% (results[89]?.getD 0)) else (eval% (results[90]?.getD 0))) else (if i < 115 then (eval% (results[91]?.getD 0)) else (eval% (results[92]?.getD 0)))) else (if i < 118 then (if i < 117 then (eval% (results[93]?.getD 0)) else (eval% (results[94]?.getD 0))) else (if i < 119 then (eval% (results[95]?.getD 0)) else (eval% (results[96]?.getD 0))))) else (if i < 124 then (if i < 122 then (if i < 121 then (eval% (results[97]?.getD 0)) else (eval% (results[98]?.getD 0))) else (if i < 123 then (eval% (results[99]?.getD 0)) else (eval% (results[100]?.getD 0)))) else (if i < 126 then (if i < 125 then (eval% (results[101]?.getD 0)) else (eval% (results[102]?.getD 0))) else (if i < 127 then (eval% (results[103]?.getD 0)) else (eval% (results[104]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block128 (i : ℕ) : ℕ := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then (eval% (results[105]?.getD 0)) else (eval% (results[106]?.getD 0))) else (if i < 131 then (eval% (results[107]?.getD 0)) else (eval% (results[108]?.getD 0)))) else (if i < 134 then (if i < 133 then (eval% (results[109]?.getD 0)) else (eval% (results[110]?.getD 0))) else (if i < 135 then (eval% (results[580]?.getD 0)) else (eval% (results[590]?.getD 0))))) else (if i < 140 then (if i < 138 then (if i < 137 then (eval% (results[600]?.getD 0)) else (eval% (results[610]?.getD 0))) else (if i < 139 then (eval% (results[620]?.getD 0)) else (eval% (results[630]?.getD 0)))) else (if i < 142 then (if i < 141 then (eval% (results[640]?.getD 0)) else (eval% (results[650]?.getD 0))) else (if i < 143 then (eval% (results[660]?.getD 0)) else (eval% (results[670]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block144 (i : ℕ) : ℕ := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then (eval% (results[258]?.getD 0)) else (eval% (results[581]?.getD 0))) else (if i < 147 then (eval% (results[591]?.getD 0)) else (eval% (results[601]?.getD 0)))) else (if i < 150 then (if i < 149 then (eval% (results[611]?.getD 0)) else (eval% (results[621]?.getD 0))) else (if i < 151 then (eval% (results[631]?.getD 0)) else (eval% (results[641]?.getD 0))))) else (if i < 156 then (if i < 154 then (if i < 153 then (eval% (results[651]?.getD 0)) else (eval% (results[661]?.getD 0))) else (if i < 155 then (eval% (results[671]?.getD 0)) else (eval% (results[259]?.getD 0)))) else (if i < 158 then (if i < 157 then (eval% (results[582]?.getD 0)) else (eval% (results[592]?.getD 0))) else (if i < 159 then (eval% (results[602]?.getD 0)) else (eval% (results[612]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block160 (i : ℕ) : ℕ := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then (eval% (results[622]?.getD 0)) else (eval% (results[632]?.getD 0))) else (if i < 163 then (eval% (results[642]?.getD 0)) else (eval% (results[652]?.getD 0)))) else (if i < 166 then (if i < 165 then (eval% (results[662]?.getD 0)) else (eval% (results[672]?.getD 0))) else (if i < 167 then (eval% (results[260]?.getD 0)) else (eval% (results[583]?.getD 0))))) else (if i < 172 then (if i < 170 then (if i < 169 then (eval% (results[593]?.getD 0)) else (eval% (results[603]?.getD 0))) else (if i < 171 then (eval% (results[613]?.getD 0)) else (eval% (results[623]?.getD 0)))) else (if i < 174 then (if i < 173 then (eval% (results[633]?.getD 0)) else (eval% (results[643]?.getD 0))) else (if i < 175 then (eval% (results[653]?.getD 0)) else (eval% (results[663]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block176 (i : ℕ) : ℕ := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then (eval% (results[673]?.getD 0)) else (eval% (results[261]?.getD 0))) else (if i < 179 then (eval% (results[570]?.getD 0)) else (eval% (results[571]?.getD 0)))) else (if i < 182 then (if i < 181 then (eval% (results[572]?.getD 0)) else (eval% (results[573]?.getD 0))) else (if i < 183 then (eval% (results[574]?.getD 0)) else (eval% (results[575]?.getD 0))))) else (if i < 188 then (if i < 186 then (if i < 185 then (eval% (results[576]?.getD 0)) else (eval% (results[577]?.getD 0))) else (if i < 187 then (eval% (results[578]?.getD 0)) else (eval% (results[579]?.getD 0)))) else (if i < 190 then (if i < 189 then (eval% (results[257]?.getD 0)) else (eval% (results[585]?.getD 0))) else (if i < 191 then (eval% (results[594]?.getD 0)) else (eval% (results[604]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block192 (i : ℕ) : ℕ := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then (eval% (results[614]?.getD 0)) else (eval% (results[624]?.getD 0))) else (if i < 195 then (eval% (results[634]?.getD 0)) else (eval% (results[644]?.getD 0)))) else (if i < 198 then (if i < 197 then (eval% (results[654]?.getD 0)) else (eval% (results[664]?.getD 0))) else (if i < 199 then (eval% (results[674]?.getD 0)) else (eval% (results[262]?.getD 0))))) else (if i < 204 then (if i < 202 then (if i < 201 then (eval% (results[584]?.getD 0)) else (eval% (results[595]?.getD 0))) else (if i < 203 then (eval% (results[605]?.getD 0)) else (eval% (results[615]?.getD 0)))) else (if i < 206 then (if i < 205 then (eval% (results[625]?.getD 0)) else (eval% (results[635]?.getD 0))) else (if i < 207 then (eval% (results[645]?.getD 0)) else (eval% (results[655]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block208 (i : ℕ) : ℕ := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then (eval% (results[665]?.getD 0)) else (eval% (results[675]?.getD 0))) else (if i < 211 then (eval% (results[263]?.getD 0)) else (eval% (results[586]?.getD 0)))) else (if i < 214 then (if i < 213 then (eval% (results[596]?.getD 0)) else (eval% (results[606]?.getD 0))) else (if i < 215 then (eval% (results[616]?.getD 0)) else (eval% (results[626]?.getD 0))))) else (if i < 220 then (if i < 218 then (if i < 217 then (eval% (results[636]?.getD 0)) else (eval% (results[646]?.getD 0))) else (if i < 219 then (eval% (results[656]?.getD 0)) else (eval% (results[666]?.getD 0)))) else (if i < 222 then (if i < 221 then (eval% (results[676]?.getD 0)) else (eval% (results[264]?.getD 0))) else (if i < 223 then (eval% (results[587]?.getD 0)) else (eval% (results[597]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block224 (i : ℕ) : ℕ := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then (eval% (results[607]?.getD 0)) else (eval% (results[617]?.getD 0))) else (if i < 227 then (eval% (results[627]?.getD 0)) else (eval% (results[637]?.getD 0)))) else (if i < 230 then (if i < 229 then (eval% (results[647]?.getD 0)) else (eval% (results[657]?.getD 0))) else (if i < 231 then (eval% (results[667]?.getD 0)) else (eval% (results[677]?.getD 0))))) else (if i < 236 then (if i < 234 then (if i < 233 then (eval% (results[266]?.getD 0)) else (eval% (results[588]?.getD 0))) else (if i < 235 then (eval% (results[598]?.getD 0)) else (eval% (results[608]?.getD 0)))) else (if i < 238 then (if i < 237 then (eval% (results[618]?.getD 0)) else (eval% (results[628]?.getD 0))) else (if i < 239 then (eval% (results[638]?.getD 0)) else (eval% (results[648]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block240 (i : ℕ) : ℕ := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then (eval% (results[658]?.getD 0)) else (eval% (results[668]?.getD 0))) else (if i < 243 then (eval% (results[678]?.getD 0)) else (eval% (results[267]?.getD 0)))) else (if i < 246 then (if i < 245 then (eval% (results[589]?.getD 0)) else (eval% (results[599]?.getD 0))) else (if i < 247 then (eval% (results[609]?.getD 0)) else (eval% (results[619]?.getD 0))))) else (if i < 252 then (if i < 250 then (if i < 249 then (eval% (results[629]?.getD 0)) else (eval% (results[639]?.getD 0))) else (if i < 251 then (eval% (results[649]?.getD 0)) else (eval% (results[659]?.getD 0)))) else (if i < 254 then (if i < 253 then (eval% (results[669]?.getD 0)) else (eval% (results[679]?.getD 0))) else (if i < 255 then (eval% (results[268]?.getD 0)) else (eval% (results[484]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block256 (i : ℕ) : ℕ := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then (eval% (results[680]?.getD 0)) else (eval% (results[505]?.getD 0))) else (if i < 259 then (eval% (results[506]?.getD 0)) else (eval% (results[518]?.getD 0)))) else (if i < 262 then (if i < 261 then (eval% (results[701]?.getD 0)) else (eval% (results[539]?.getD 0))) else (if i < 263 then (eval% (results[722]?.getD 0)) else (eval% (results[560]?.getD 0))))) else (if i < 268 then (if i < 266 then (if i < 265 then (eval% (results[743]?.getD 0)) else (eval% (results[279]?.getD 0))) else (if i < 267 then (eval% (results[462]?.getD 0)) else (eval% (results[463]?.getD 0)))) else (if i < 270 then (if i < 269 then (eval% (results[464]?.getD 0)) else (eval% (results[465]?.getD 0))) else (if i < 271 then (eval% (results[466]?.getD 0)) else (eval% (results[467]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block272 (i : ℕ) : ℕ := (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then (eval% (results[468]?.getD 0)) else (eval% (results[469]?.getD 0))) else (if i < 275 then (eval% (results[470]?.getD 0)) else (eval% (results[471]?.getD 0)))) else (if i < 278 then (if i < 277 then (eval% (results[273]?.getD 0)) else (eval% (results[485]?.getD 0))) else (if i < 279 then (eval% (results[683]?.getD 0)) else (eval% (results[1545]?.getD 0))))) else (if i < 284 then (if i < 282 then (if i < 281 then (eval% (results[1548]?.getD 0)) else (eval% (results[519]?.getD 0))) else (if i < 283 then (eval% (results[702]?.getD 0)) else (eval% (results[540]?.getD 0)))) else (if i < 286 then (if i < 285 then (eval% (results[724]?.getD 0)) else (eval% (results[561]?.getD 0))) else (if i < 287 then (eval% (results[744]?.getD 0)) else (eval% (results[280]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block288 (i : ℕ) : ℕ := (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then (eval% (results[486]?.getD 0)) else (eval% (results[684]?.getD 0))) else (if i < 291 then (eval% (results[1549]?.getD 0)) else (eval% (results[1550]?.getD 0)))) else (if i < 294 then (if i < 293 then (eval% (results[520]?.getD 0)) else (eval% (results[703]?.getD 0))) else (if i < 295 then (eval% (results[541]?.getD 0)) else (eval% (results[727]?.getD 0))))) else (if i < 300 then (if i < 298 then (if i < 297 then (eval% (results[562]?.getD 0)) else (eval% (results[745]?.getD 0))) else (if i < 299 then (eval% (results[281]?.getD 0)) else (eval% (results[487]?.getD 0)))) else (if i < 302 then (if i < 301 then (eval% (results[685]?.getD 0)) else (eval% (results[1551]?.getD 0))) else (if i < 303 then (eval% (results[1546]?.getD 0)) else (eval% (results[521]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block304 (i : ℕ) : ℕ := (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then (eval% (results[704]?.getD 0)) else (eval% (results[542]?.getD 0))) else (if i < 307 then (eval% (results[729]?.getD 0)) else (eval% (results[563]?.getD 0)))) else (if i < 310 then (if i < 309 then (eval% (results[746]?.getD 0)) else (eval% (results[282]?.getD 0))) else (if i < 311 then (eval% (results[488]?.getD 0)) else (eval% (results[686]?.getD 0))))) else (if i < 316 then (if i < 314 then (if i < 313 then (eval% (results[1552]?.getD 0)) else (eval% (results[1544]?.getD 0))) else (if i < 315 then (eval% (results[522]?.getD 0)) else (eval% (results[705]?.getD 0)))) else (if i < 318 then (if i < 317 then (eval% (results[544]?.getD 0)) else (eval% (results[730]?.getD 0))) else (if i < 319 then (eval% (results[564]?.getD 0)) else (eval% (results[747]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block320 (i : ℕ) : ℕ := (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then (eval% (results[283]?.getD 0)) else (eval% (results[489]?.getD 0))) else (if i < 323 then (eval% (results[687]?.getD 0)) else (eval% (results[1553]?.getD 0)))) else (if i < 326 then (if i < 325 then (eval% (results[1554]?.getD 0)) else (eval% (results[523]?.getD 0))) else (if i < 327 then (eval% (results[706]?.getD 0)) else (eval% (results[545]?.getD 0))))) else (if i < 332 then (if i < 330 then (if i < 329 then (eval% (results[731]?.getD 0)) else (eval% (results[565]?.getD 0))) else (if i < 331 then (eval% (results[748]?.getD 0)) else (eval% (results[284]?.getD 0)))) else (if i < 334 then (if i < 333 then (eval% (results[490]?.getD 0)) else (eval% (results[682]?.getD 0))) else (if i < 335 then (eval% (results[1555]?.getD 0)) else (eval% (results[1556]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block336 (i : ℕ) : ℕ := (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then (eval% (results[524]?.getD 0)) else (eval% (results[707]?.getD 0))) else (if i < 339 then (eval% (results[543]?.getD 0)) else (eval% (results[732]?.getD 0)))) else (if i < 342 then (if i < 341 then (eval% (results[566]?.getD 0)) else (eval% (results[749]?.getD 0))) else (if i < 343 then (eval% (results[285]?.getD 0)) else (eval% (results[491]?.getD 0))))) else (if i < 348 then (if i < 346 then (if i < 345 then (eval% (results[689]?.getD 0)) else (eval% (results[1557]?.getD 0))) else (if i < 347 then (eval% (results[1558]?.getD 0)) else (eval% (results[525]?.getD 0)))) else (if i < 350 then (if i < 349 then (eval% (results[708]?.getD 0)) else (eval% (results[546]?.getD 0))) else (if i < 351 then (eval% (results[733]?.getD 0)) else (eval% (results[567]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block352 (i : ℕ) : ℕ := (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then (eval% (results[750]?.getD 0)) else (eval% (results[286]?.getD 0))) else (if i < 355 then (eval% (results[492]?.getD 0)) else (eval% (results[690]?.getD 0)))) else (if i < 358 then (if i < 357 then (eval% (results[1559]?.getD 0)) else (eval% (results[1560]?.getD 0))) else (if i < 359 then (eval% (results[526]?.getD 0)) else (eval% (results[709]?.getD 0))))) else (if i < 364 then (if i < 362 then (if i < 361 then (eval% (results[547]?.getD 0)) else (eval% (results[734]?.getD 0))) else (if i < 363 then (eval% (results[568]?.getD 0)) else (eval% (results[751]?.getD 0)))) else (if i < 366 then (if i < 365 then (eval% (results[287]?.getD 0)) else (eval% (results[493]?.getD 0))) else (if i < 367 then (eval% (results[691]?.getD 0)) else (eval% (results[1547]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block368 (i : ℕ) : ℕ := (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then (eval% (results[1561]?.getD 0)) else (eval% (results[527]?.getD 0))) else (if i < 371 then (eval% (results[710]?.getD 0)) else (eval% (results[548]?.getD 0)))) else (if i < 374 then (if i < 373 then (eval% (results[725]?.getD 0)) else (eval% (results[569]?.getD 0))) else (if i < 375 then (eval% (results[752]?.getD 0)) else (eval% (results[288]?.getD 0))))) else (if i < 380 then (if i < 378 then (if i < 377 then (eval% (results[787]?.getD 0)) else (eval% (results[798]?.getD 0))) else (if i < 379 then (eval% (results[809]?.getD 0)) else (eval% (results[820]?.getD 0)))) else (if i < 382 then (if i < 381 then (eval% (results[831]?.getD 0)) else (eval% (results[842]?.getD 0))) else (if i < 383 then (eval% (results[853]?.getD 0)) else (eval% (results[864]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block384 (i : ℕ) : ℕ := (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then (eval% (results[897]?.getD 0)) else (eval% (results[908]?.getD 0))) else (if i < 387 then (eval% (results[334]?.getD 0)) else (eval% (results[788]?.getD 0)))) else (if i < 390 then (if i < 389 then (eval% (results[800]?.getD 0)) else (eval% (results[810]?.getD 0))) else (if i < 391 then (eval% (results[822]?.getD 0)) else (eval% (results[832]?.getD 0))))) else (if i < 396 then (if i < 394 then (if i < 393 then (eval% (results[844]?.getD 0)) else (eval% (results[854]?.getD 0))) else (if i < 395 then (eval% (results[866]?.getD 0)) else (eval% (results[898]?.getD 0)))) else (if i < 398 then (if i < 397 then (eval% (results[910]?.getD 0)) else (eval% (results[335]?.getD 0))) else (if i < 399 then (eval% (results[789]?.getD 0)) else (eval% (results[801]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block400 (i : ℕ) : ℕ := (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then (eval% (results[811]?.getD 0)) else (eval% (results[823]?.getD 0))) else (if i < 403 then (eval% (results[833]?.getD 0)) else (eval% (results[845]?.getD 0)))) else (if i < 406 then (if i < 405 then (eval% (results[855]?.getD 0)) else (eval% (results[867]?.getD 0))) else (if i < 407 then (eval% (results[899]?.getD 0)) else (eval% (results[911]?.getD 0))))) else (if i < 412 then (if i < 410 then (if i < 409 then (eval% (results[337]?.getD 0)) else (eval% (results[790]?.getD 0))) else (if i < 411 then (eval% (results[802]?.getD 0)) else (eval% (results[812]?.getD 0)))) else (if i < 414 then (if i < 413 then (eval% (results[824]?.getD 0)) else (eval% (results[834]?.getD 0))) else (if i < 415 then (eval% (results[846]?.getD 0)) else (eval% (results[856]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block416 (i : ℕ) : ℕ := (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then (eval% (results[868]?.getD 0)) else (eval% (results[900]?.getD 0))) else (if i < 419 then (eval% (results[912]?.getD 0)) else (eval% (results[338]?.getD 0)))) else (if i < 422 then (if i < 421 then (eval% (results[791]?.getD 0)) else (eval% (results[803]?.getD 0))) else (if i < 423 then (eval% (results[813]?.getD 0)) else (eval% (results[825]?.getD 0))))) else (if i < 428 then (if i < 426 then (if i < 425 then (eval% (results[835]?.getD 0)) else (eval% (results[847]?.getD 0))) else (if i < 427 then (eval% (results[857]?.getD 0)) else (eval% (results[869]?.getD 0)))) else (if i < 430 then (if i < 429 then (eval% (results[901]?.getD 0)) else (eval% (results[913]?.getD 0))) else (if i < 431 then (eval% (results[339]?.getD 0)) else (eval% (results[792]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block432 (i : ℕ) : ℕ := (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then (eval% (results[799]?.getD 0)) else (eval% (results[814]?.getD 0))) else (if i < 435 then (eval% (results[821]?.getD 0)) else (eval% (results[836]?.getD 0)))) else (if i < 438 then (if i < 437 then (eval% (results[843]?.getD 0)) else (eval% (results[858]?.getD 0))) else (if i < 439 then (eval% (results[865]?.getD 0)) else (eval% (results[902]?.getD 0))))) else (if i < 444 then (if i < 442 then (if i < 441 then (eval% (results[909]?.getD 0)) else (eval% (results[340]?.getD 0))) else (if i < 443 then (eval% (results[793]?.getD 0)) else (eval% (results[804]?.getD 0)))) else (if i < 446 then (if i < 445 then (eval% (results[815]?.getD 0)) else (eval% (results[826]?.getD 0))) else (if i < 447 then (eval% (results[837]?.getD 0)) else (eval% (results[848]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block448 (i : ℕ) : ℕ := (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then (eval% (results[859]?.getD 0)) else (eval% (results[870]?.getD 0))) else (if i < 451 then (eval% (results[903]?.getD 0)) else (eval% (results[914]?.getD 0)))) else (if i < 454 then (if i < 453 then (eval% (results[336]?.getD 0)) else (eval% (results[794]?.getD 0))) else (if i < 455 then (eval% (results[805]?.getD 0)) else (eval% (results[816]?.getD 0))))) else (if i < 460 then (if i < 458 then (if i < 457 then (eval% (results[827]?.getD 0)) else (eval% (results[838]?.getD 0))) else (if i < 459 then (eval% (results[849]?.getD 0)) else (eval% (results[860]?.getD 0)))) else (if i < 462 then (if i < 461 then (eval% (results[871]?.getD 0)) else (eval% (results[904]?.getD 0))) else (if i < 463 then (eval% (results[915]?.getD 0)) else (eval% (results[341]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block464 (i : ℕ) : ℕ := (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then (eval% (results[795]?.getD 0)) else (eval% (results[806]?.getD 0))) else (if i < 467 then (eval% (results[817]?.getD 0)) else (eval% (results[828]?.getD 0)))) else (if i < 470 then (if i < 469 then (eval% (results[839]?.getD 0)) else (eval% (results[850]?.getD 0))) else (if i < 471 then (eval% (results[861]?.getD 0)) else (eval% (results[872]?.getD 0))))) else (if i < 476 then (if i < 474 then (if i < 473 then (eval% (results[905]?.getD 0)) else (eval% (results[916]?.getD 0))) else (if i < 475 then (eval% (results[342]?.getD 0)) else (eval% (results[796]?.getD 0)))) else (if i < 478 then (if i < 477 then (eval% (results[807]?.getD 0)) else (eval% (results[818]?.getD 0))) else (if i < 479 then (eval% (results[829]?.getD 0)) else (eval% (results[840]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block480 (i : ℕ) : ℕ := (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then (eval% (results[851]?.getD 0)) else (eval% (results[862]?.getD 0))) else (if i < 483 then (eval% (results[873]?.getD 0)) else (eval% (results[906]?.getD 0)))) else (if i < 486 then (if i < 485 then (eval% (results[917]?.getD 0)) else (eval% (results[343]?.getD 0))) else (if i < 487 then (eval% (results[797]?.getD 0)) else (eval% (results[808]?.getD 0))))) else (if i < 492 then (if i < 490 then (if i < 489 then (eval% (results[819]?.getD 0)) else (eval% (results[830]?.getD 0))) else (if i < 491 then (eval% (results[841]?.getD 0)) else (eval% (results[852]?.getD 0)))) else (if i < 494 then (if i < 493 then (eval% (results[863]?.getD 0)) else (eval% (results[874]?.getD 0))) else (if i < 495 then (eval% (results[907]?.getD 0)) else (eval% (results[918]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block496 (i : ℕ) : ℕ := (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then (eval% (results[344]?.getD 0)) else (eval% (results[919]?.getD 0))) else (if i < 499 then (eval% (results[930]?.getD 0)) else (eval% (results[941]?.getD 0)))) else (if i < 502 then (if i < 501 then (eval% (results[952]?.getD 0)) else (eval% (results[963]?.getD 0))) else (if i < 503 then (eval% (results[974]?.getD 0)) else (eval% (results[985]?.getD 0))))) else (if i < 508 then (if i < 506 then (if i < 505 then (eval% (results[996]?.getD 0)) else (eval% (results[1007]?.getD 0))) else (if i < 507 then (eval% (results[1018]?.getD 0)) else (eval% (results[350]?.getD 0)))) else (if i < 510 then (if i < 509 then (eval% (results[920]?.getD 0)) else (eval% (results[931]?.getD 0))) else (if i < 511 then (eval% (results[942]?.getD 0)) else (eval% (results[953]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block512 (i : ℕ) : ℕ := (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then (eval% (results[964]?.getD 0)) else (eval% (results[975]?.getD 0))) else (if i < 515 then (eval% (results[986]?.getD 0)) else (eval% (results[997]?.getD 0)))) else (if i < 518 then (if i < 517 then (eval% (results[1008]?.getD 0)) else (eval% (results[1019]?.getD 0))) else (if i < 519 then (eval% (results[351]?.getD 0)) else (eval% (results[921]?.getD 0))))) else (if i < 524 then (if i < 522 then (if i < 521 then (eval% (results[932]?.getD 0)) else (eval% (results[943]?.getD 0))) else (if i < 523 then (eval% (results[954]?.getD 0)) else (eval% (results[965]?.getD 0)))) else (if i < 526 then (if i < 525 then (eval% (results[976]?.getD 0)) else (eval% (results[987]?.getD 0))) else (if i < 527 then (eval% (results[998]?.getD 0)) else (eval% (results[1009]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block528 (i : ℕ) : ℕ := (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then (eval% (results[1020]?.getD 0)) else (eval% (results[352]?.getD 0))) else (if i < 531 then (eval% (results[922]?.getD 0)) else (eval% (results[933]?.getD 0)))) else (if i < 534 then (if i < 533 then (eval% (results[944]?.getD 0)) else (eval% (results[955]?.getD 0))) else (if i < 535 then (eval% (results[966]?.getD 0)) else (eval% (results[977]?.getD 0))))) else (if i < 540 then (if i < 538 then (if i < 537 then (eval% (results[988]?.getD 0)) else (eval% (results[999]?.getD 0))) else (if i < 539 then (eval% (results[1010]?.getD 0)) else (eval% (results[1021]?.getD 0)))) else (if i < 542 then (if i < 541 then (eval% (results[354]?.getD 0)) else (eval% (results[923]?.getD 0))) else (if i < 543 then (eval% (results[934]?.getD 0)) else (eval% (results[945]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block544 (i : ℕ) : ℕ := (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then (eval% (results[956]?.getD 0)) else (eval% (results[967]?.getD 0))) else (if i < 547 then (eval% (results[978]?.getD 0)) else (eval% (results[989]?.getD 0)))) else (if i < 550 then (if i < 549 then (eval% (results[1000]?.getD 0)) else (eval% (results[1011]?.getD 0))) else (if i < 551 then (eval% (results[1022]?.getD 0)) else (eval% (results[355]?.getD 0))))) else (if i < 556 then (if i < 554 then (if i < 553 then (eval% (results[924]?.getD 0)) else (eval% (results[935]?.getD 0))) else (if i < 555 then (eval% (results[946]?.getD 0)) else (eval% (results[957]?.getD 0)))) else (if i < 558 then (if i < 557 then (eval% (results[968]?.getD 0)) else (eval% (results[979]?.getD 0))) else (if i < 559 then (eval% (results[990]?.getD 0)) else (eval% (results[1001]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block560 (i : ℕ) : ℕ := (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then (eval% (results[1012]?.getD 0)) else (eval% (results[1023]?.getD 0))) else (if i < 563 then (eval% (results[356]?.getD 0)) else (eval% (results[925]?.getD 0)))) else (if i < 566 then (if i < 565 then (eval% (results[936]?.getD 0)) else (eval% (results[947]?.getD 0))) else (if i < 567 then (eval% (results[958]?.getD 0)) else (eval% (results[969]?.getD 0))))) else (if i < 572 then (if i < 570 then (if i < 569 then (eval% (results[980]?.getD 0)) else (eval% (results[991]?.getD 0))) else (if i < 571 then (eval% (results[1002]?.getD 0)) else (eval% (results[1013]?.getD 0)))) else (if i < 574 then (if i < 573 then (eval% (results[1024]?.getD 0)) else (eval% (results[357]?.getD 0))) else (if i < 575 then (eval% (results[926]?.getD 0)) else (eval% (results[937]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block576 (i : ℕ) : ℕ := (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then (eval% (results[948]?.getD 0)) else (eval% (results[959]?.getD 0))) else (if i < 579 then (eval% (results[970]?.getD 0)) else (eval% (results[981]?.getD 0)))) else (if i < 582 then (if i < 581 then (eval% (results[992]?.getD 0)) else (eval% (results[1003]?.getD 0))) else (if i < 583 then (eval% (results[1014]?.getD 0)) else (eval% (results[1025]?.getD 0))))) else (if i < 588 then (if i < 586 then (if i < 585 then (eval% (results[358]?.getD 0)) else (eval% (results[927]?.getD 0))) else (if i < 587 then (eval% (results[938]?.getD 0)) else (eval% (results[949]?.getD 0)))) else (if i < 590 then (if i < 589 then (eval% (results[960]?.getD 0)) else (eval% (results[971]?.getD 0))) else (if i < 591 then (eval% (results[982]?.getD 0)) else (eval% (results[993]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block592 (i : ℕ) : ℕ := (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then (eval% (results[1004]?.getD 0)) else (eval% (results[1015]?.getD 0))) else (if i < 595 then (eval% (results[1026]?.getD 0)) else (eval% (results[359]?.getD 0)))) else (if i < 598 then (if i < 597 then (eval% (results[928]?.getD 0)) else (eval% (results[939]?.getD 0))) else (if i < 599 then (eval% (results[950]?.getD 0)) else (eval% (results[961]?.getD 0))))) else (if i < 604 then (if i < 602 then (if i < 601 then (eval% (results[972]?.getD 0)) else (eval% (results[983]?.getD 0))) else (if i < 603 then (eval% (results[994]?.getD 0)) else (eval% (results[1005]?.getD 0)))) else (if i < 606 then (if i < 605 then (eval% (results[1016]?.getD 0)) else (eval% (results[1027]?.getD 0))) else (if i < 607 then (eval% (results[360]?.getD 0)) else (eval% (results[929]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block608 (i : ℕ) : ℕ := (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then (eval% (results[940]?.getD 0)) else (eval% (results[951]?.getD 0))) else (if i < 611 then (eval% (results[962]?.getD 0)) else (eval% (results[973]?.getD 0)))) else (if i < 614 then (if i < 613 then (eval% (results[984]?.getD 0)) else (eval% (results[995]?.getD 0))) else (if i < 615 then (eval% (results[1006]?.getD 0)) else (eval% (results[1017]?.getD 0))))) else (if i < 620 then (if i < 618 then (if i < 617 then (eval% (results[1028]?.getD 0)) else (eval% (results[353]?.getD 0))) else (if i < 619 then (eval% (results[1029]?.getD 0)) else (eval% (results[1040]?.getD 0)))) else (if i < 622 then (if i < 621 then (eval% (results[1051]?.getD 0)) else (eval% (results[1062]?.getD 0))) else (if i < 623 then (eval% (results[1073]?.getD 0)) else (eval% (results[1084]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block624 (i : ℕ) : ℕ := (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then (eval% (results[1095]?.getD 0)) else (eval% (results[1106]?.getD 0))) else (if i < 627 then (eval% (results[1117]?.getD 0)) else (eval% (results[1128]?.getD 0)))) else (if i < 630 then (if i < 629 then (eval% (results[366]?.getD 0)) else (eval% (results[1030]?.getD 0))) else (if i < 631 then (eval% (results[1041]?.getD 0)) else (eval% (results[1052]?.getD 0))))) else (if i < 636 then (if i < 634 then (if i < 633 then (eval% (results[1063]?.getD 0)) else (eval% (results[1074]?.getD 0))) else (if i < 635 then (eval% (results[1085]?.getD 0)) else (eval% (results[1096]?.getD 0)))) else (if i < 638 then (if i < 637 then (eval% (results[1107]?.getD 0)) else (eval% (results[1118]?.getD 0))) else (if i < 639 then (eval% (results[1129]?.getD 0)) else (eval% (results[367]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block640 (i : ℕ) : ℕ := (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then (eval% (results[1031]?.getD 0)) else (eval% (results[1042]?.getD 0))) else (if i < 643 then (eval% (results[1054]?.getD 0)) else (eval% (results[1064]?.getD 0)))) else (if i < 646 then (if i < 645 then (eval% (results[1075]?.getD 0)) else (eval% (results[1086]?.getD 0))) else (if i < 647 then (eval% (results[1097]?.getD 0)) else (eval% (results[1108]?.getD 0))))) else (if i < 652 then (if i < 650 then (if i < 649 then (eval% (results[1119]?.getD 0)) else (eval% (results[1130]?.getD 0))) else (if i < 651 then (eval% (results[368]?.getD 0)) else (eval% (results[1032]?.getD 0)))) else (if i < 654 then (if i < 653 then (eval% (results[1043]?.getD 0)) else (eval% (results[1055]?.getD 0))) else (if i < 655 then (eval% (results[1065]?.getD 0)) else (eval% (results[1076]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block656 (i : ℕ) : ℕ := (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then (eval% (results[1087]?.getD 0)) else (eval% (results[1098]?.getD 0))) else (if i < 659 then (eval% (results[1109]?.getD 0)) else (eval% (results[1120]?.getD 0)))) else (if i < 662 then (if i < 661 then (eval% (results[1131]?.getD 0)) else (eval% (results[369]?.getD 0))) else (if i < 663 then (eval% (results[1033]?.getD 0)) else (eval% (results[1044]?.getD 0))))) else (if i < 668 then (if i < 666 then (if i < 665 then (eval% (results[1053]?.getD 0)) else (eval% (results[1066]?.getD 0))) else (if i < 667 then (eval% (results[1077]?.getD 0)) else (eval% (results[1090]?.getD 0)))) else (if i < 670 then (if i < 669 then (eval% (results[1099]?.getD 0)) else (eval% (results[1110]?.getD 0))) else (if i < 671 then (eval% (results[1121]?.getD 0)) else (eval% (results[1132]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block672 (i : ℕ) : ℕ := (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then (eval% (results[370]?.getD 0)) else (eval% (results[1034]?.getD 0))) else (if i < 675 then (eval% (results[1046]?.getD 0)) else (eval% (results[1056]?.getD 0)))) else (if i < 678 then (if i < 677 then (eval% (results[1069]?.getD 0)) else (eval% (results[1078]?.getD 0))) else (if i < 679 then (eval% (results[1091]?.getD 0)) else (eval% (results[1101]?.getD 0))))) else (if i < 684 then (if i < 682 then (if i < 681 then (eval% (results[1113]?.getD 0)) else (eval% (results[1123]?.getD 0))) else (if i < 683 then (eval% (results[1135]?.getD 0)) else (eval% (results[371]?.getD 0)))) else (if i < 686 then (if i < 685 then (eval% (results[1035]?.getD 0)) else (eval% (results[1047]?.getD 0))) else (if i < 687 then (eval% (results[1057]?.getD 0)) else (eval% (results[1070]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block688 (i : ℕ) : ℕ := (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then (eval% (results[1079]?.getD 0)) else (eval% (results[1092]?.getD 0))) else (if i < 691 then (eval% (results[1102]?.getD 0)) else (eval% (results[1114]?.getD 0)))) else (if i < 694 then (if i < 693 then (eval% (results[1124]?.getD 0)) else (eval% (results[1136]?.getD 0))) else (if i < 695 then (eval% (results[372]?.getD 0)) else (eval% (results[1036]?.getD 0))))) else (if i < 700 then (if i < 698 then (if i < 697 then (eval% (results[1048]?.getD 0)) else (eval% (results[1058]?.getD 0))) else (if i < 699 then (eval% (results[1071]?.getD 0)) else (eval% (results[1080]?.getD 0)))) else (if i < 702 then (if i < 701 then (eval% (results[1089]?.getD 0)) else (eval% (results[1100]?.getD 0))) else (if i < 703 then (eval% (results[1115]?.getD 0)) else (eval% (results[1122]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block704 (i : ℕ) : ℕ := (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then (eval% (results[1137]?.getD 0)) else (eval% (results[373]?.getD 0))) else (if i < 707 then (eval% (results[1037]?.getD 0)) else (eval% (results[1049]?.getD 0)))) else (if i < 710 then (if i < 709 then (eval% (results[1059]?.getD 0)) else (eval% (results[1068]?.getD 0))) else (if i < 711 then (eval% (results[1081]?.getD 0)) else (eval% (results[1088]?.getD 0))))) else (if i < 716 then (if i < 714 then (if i < 713 then (eval% (results[1103]?.getD 0)) else (eval% (results[1112]?.getD 0))) else (if i < 715 then (eval% (results[1125]?.getD 0)) else (eval% (results[1134]?.getD 0)))) else (if i < 718 then (if i < 717 then (eval% (results[375]?.getD 0)) else (eval% (results[1038]?.getD 0))) else (if i < 719 then (eval% (results[1045]?.getD 0)) else (eval% (results[1060]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block720 (i : ℕ) : ℕ := (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then (eval% (results[1072]?.getD 0)) else (eval% (results[1083]?.getD 0))) else (if i < 723 then (eval% (results[1093]?.getD 0)) else (eval% (results[1104]?.getD 0)))) else (if i < 726 then (if i < 725 then (eval% (results[1116]?.getD 0)) else (eval% (results[1126]?.getD 0))) else (if i < 727 then (eval% (results[1138]?.getD 0)) else (eval% (results[376]?.getD 0))))) else (if i < 732 then (if i < 730 then (if i < 729 then (eval% (results[1039]?.getD 0)) else (eval% (results[1050]?.getD 0))) else (if i < 731 then (eval% (results[1061]?.getD 0)) else (eval% (results[1067]?.getD 0)))) else (if i < 734 then (if i < 733 then (eval% (results[1082]?.getD 0)) else (eval% (results[1094]?.getD 0))) else (if i < 735 then (eval% (results[1105]?.getD 0)) else (eval% (results[1111]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block736 (i : ℕ) : ℕ := (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then (eval% (results[1127]?.getD 0)) else (eval% (results[1133]?.getD 0))) else (if i < 739 then (eval% (results[377]?.getD 0)) else (eval% (results[382]?.getD 0)))) else (if i < 742 then (if i < 741 then (eval% (results[294]?.getD 0)) else (eval% (results[398]?.getD 0))) else (if i < 743 then (eval% (results[299]?.getD 0)) else (eval% (results[414]?.getD 0))))) else (if i < 748 then (if i < 746 then (if i < 745 then (eval% (results[304]?.getD 0)) else (eval% (results[430]?.getD 0))) else (if i < 747 then (eval% (results[309]?.getD 0)) else (eval% (results[446]?.getD 0)))) else (if i < 750 then (if i < 749 then (eval% (results[314]?.getD 0)) else (eval% (results[242]?.getD 0))) else (if i < 751 then (eval% (results[383]?.getD 0)) else (eval% (results[295]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block752 (i : ℕ) : ℕ := (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then (eval% (results[399]?.getD 0)) else (eval% (results[300]?.getD 0))) else (if i < 755 then (eval% (results[415]?.getD 0)) else (eval% (results[305]?.getD 0)))) else (if i < 758 then (if i < 757 then (eval% (results[431]?.getD 0)) else (eval% (results[310]?.getD 0))) else (if i < 759 then (eval% (results[447]?.getD 0)) else (eval% (results[315]?.getD 0))))) else (if i < 764 then (if i < 762 then (if i < 761 then (eval% (results[243]?.getD 0)) else (eval% (results[384]?.getD 0))) else (if i < 763 then (eval% (results[296]?.getD 0)) else (eval% (results[400]?.getD 0)))) else (if i < 766 then (if i < 765 then (eval% (results[301]?.getD 0)) else (eval% (results[416]?.getD 0))) else (if i < 767 then (eval% (results[306]?.getD 0)) else (eval% (results[432]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block768 (i : ℕ) : ℕ := (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then (eval% (results[311]?.getD 0)) else (eval% (results[448]?.getD 0))) else (if i < 771 then (eval% (results[316]?.getD 0)) else (eval% (results[244]?.getD 0)))) else (if i < 774 then (if i < 773 then (eval% (results[385]?.getD 0)) else (eval% (results[297]?.getD 0))) else (if i < 775 then (eval% (results[401]?.getD 0)) else (eval% (results[302]?.getD 0))))) else (if i < 780 then (if i < 778 then (if i < 777 then (eval% (results[417]?.getD 0)) else (eval% (results[307]?.getD 0))) else (if i < 779 then (eval% (results[433]?.getD 0)) else (eval% (results[312]?.getD 0)))) else (if i < 782 then (if i < 781 then (eval% (results[449]?.getD 0)) else (eval% (results[317]?.getD 0))) else (if i < 783 then (eval% (results[245]?.getD 0)) else (eval% (results[386]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block784 (i : ℕ) : ℕ := (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then (eval% (results[298]?.getD 0)) else (eval% (results[402]?.getD 0))) else (if i < 787 then (eval% (results[303]?.getD 0)) else (eval% (results[418]?.getD 0)))) else (if i < 790 then (if i < 789 then (eval% (results[308]?.getD 0)) else (eval% (results[434]?.getD 0))) else (if i < 791 then (eval% (results[313]?.getD 0)) else (eval% (results[450]?.getD 0))))) else (if i < 796 then (if i < 794 then (if i < 793 then (eval% (results[318]?.getD 0)) else (eval% (results[246]?.getD 0))) else (if i < 795 then (eval% (results[213]?.getD 0)) else (eval% (results[111]?.getD 0)))) else (if i < 798 then (if i < 797 then (eval% (results[216]?.getD 0)) else (eval% (results[112]?.getD 0))) else (if i < 799 then (eval% (results[219]?.getD 0)) else (eval% (results[113]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block800 (i : ℕ) : ℕ := (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then (eval% (results[222]?.getD 0)) else (eval% (results[114]?.getD 0))) else (if i < 803 then (eval% (results[226]?.getD 0)) else (eval% (results[115]?.getD 0)))) else (if i < 806 then (if i < 805 then 0 else (eval% (results[116]?.getD 0))) else (if i < 807 then (eval% (results[117]?.getD 0)) else (eval% (results[118]?.getD 0))))) else (if i < 812 then (if i < 810 then (if i < 809 then (eval% (results[119]?.getD 0)) else (eval% (results[120]?.getD 0))) else (if i < 811 then (eval% (results[121]?.getD 0)) else (eval% (results[122]?.getD 0)))) else (if i < 814 then (if i < 813 then (eval% (results[123]?.getD 0)) else (eval% (results[124]?.getD 0))) else (if i < 815 then (eval% (results[126]?.getD 0)) else (eval% (results[127]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block816 (i : ℕ) : ℕ := (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then (eval% (results[128]?.getD 0)) else (eval% (results[129]?.getD 0))) else (if i < 819 then (eval% (results[130]?.getD 0)) else (eval% (results[131]?.getD 0)))) else (if i < 822 then (if i < 821 then (eval% (results[132]?.getD 0)) else (eval% (results[133]?.getD 0))) else (if i < 823 then (eval% (results[134]?.getD 0)) else (eval% (results[135]?.getD 0))))) else (if i < 828 then (if i < 826 then (if i < 825 then (eval% (results[136]?.getD 0)) else (eval% (results[138]?.getD 0))) else (if i < 827 then (eval% (results[139]?.getD 0)) else (eval% (results[140]?.getD 0)))) else (if i < 830 then (if i < 829 then (eval% (results[141]?.getD 0)) else (eval% (results[142]?.getD 0))) else (if i < 831 then (eval% (results[143]?.getD 0)) else (eval% (results[144]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block832 (i : ℕ) : ℕ := (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then (eval% (results[145]?.getD 0)) else (eval% (results[146]?.getD 0))) else (if i < 835 then (eval% (results[147]?.getD 0)) else (eval% (results[148]?.getD 0)))) else (if i < 838 then (if i < 837 then (eval% (results[150]?.getD 0)) else (eval% (results[151]?.getD 0))) else (if i < 839 then (eval% (results[152]?.getD 0)) else (eval% (results[153]?.getD 0))))) else (if i < 844 then (if i < 842 then (if i < 841 then (eval% (results[154]?.getD 0)) else (eval% (results[155]?.getD 0))) else (if i < 843 then (eval% (results[156]?.getD 0)) else (eval% (results[157]?.getD 0)))) else (if i < 846 then (if i < 845 then (eval% (results[158]?.getD 0)) else (eval% (results[159]?.getD 0))) else (if i < 847 then (eval% (results[160]?.getD 0)) else (eval% (results[162]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block848 (i : ℕ) : ℕ := (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then (eval% (results[163]?.getD 0)) else (eval% (results[164]?.getD 0))) else (if i < 851 then (eval% (results[165]?.getD 0)) else (eval% (results[166]?.getD 0)))) else (if i < 854 then (if i < 853 then (eval% (results[167]?.getD 0)) else (eval% (results[168]?.getD 0))) else (if i < 855 then (eval% (results[169]?.getD 0)) else (eval% (results[170]?.getD 0))))) else (if i < 860 then (if i < 858 then (if i < 857 then (eval% (results[171]?.getD 0)) else (eval% (results[172]?.getD 0))) else (if i < 859 then (eval% (results[174]?.getD 0)) else (eval% (results[175]?.getD 0)))) else (if i < 862 then (if i < 861 then (eval% (results[176]?.getD 0)) else (eval% (results[177]?.getD 0))) else (if i < 863 then (eval% (results[178]?.getD 0)) else (eval% (results[179]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block864 (i : ℕ) : ℕ := (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then (eval% (results[180]?.getD 0)) else (eval% (results[181]?.getD 0))) else (if i < 867 then (eval% (results[182]?.getD 0)) else (eval% (results[183]?.getD 0)))) else (if i < 870 then (if i < 869 then (eval% (results[184]?.getD 0)) else (eval% (results[186]?.getD 0))) else (if i < 871 then (eval% (results[187]?.getD 0)) else (eval% (results[188]?.getD 0))))) else (if i < 876 then (if i < 874 then (if i < 873 then (eval% (results[189]?.getD 0)) else (eval% (results[190]?.getD 0))) else (if i < 875 then (eval% (results[191]?.getD 0)) else (eval% (results[192]?.getD 0)))) else (if i < 878 then (if i < 877 then (eval% (results[193]?.getD 0)) else (eval% (results[194]?.getD 0))) else (if i < 879 then (eval% (results[195]?.getD 0)) else (eval% (results[196]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block880 (i : ℕ) : ℕ := (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then (eval% (results[198]?.getD 0)) else (eval% (results[199]?.getD 0))) else (if i < 883 then (eval% (results[200]?.getD 0)) else (eval% (results[201]?.getD 0)))) else (if i < 886 then (if i < 885 then (eval% (results[202]?.getD 0)) else (eval% (results[203]?.getD 0))) else (if i < 887 then (eval% (results[204]?.getD 0)) else (eval% (results[205]?.getD 0))))) else (if i < 892 then (if i < 890 then (if i < 889 then (eval% (results[206]?.getD 0)) else (eval% (results[207]?.getD 0))) else (if i < 891 then (eval% (results[208]?.getD 0)) else (eval% (results[210]?.getD 0)))) else (if i < 894 then (if i < 893 then (eval% (results[211]?.getD 0)) else (eval% (results[212]?.getD 0))) else (if i < 895 then (eval% (results[214]?.getD 0)) else (eval% (results[215]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block896 (i : ℕ) : ℕ := (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then (eval% (results[217]?.getD 0)) else (eval% (results[218]?.getD 0))) else (if i < 899 then (eval% (results[220]?.getD 0)) else (eval% (results[221]?.getD 0)))) else (if i < 902 then (if i < 901 then (eval% (results[223]?.getD 0)) else (eval% (results[224]?.getD 0))) else (if i < 903 then (eval% (results[228]?.getD 0)) else (eval% (results[229]?.getD 0))))) else (if i < 908 then (if i < 906 then (if i < 905 then (eval% (results[230]?.getD 0)) else (eval% (results[231]?.getD 0))) else (if i < 907 then (eval% (results[232]?.getD 0)) else (eval% (results[233]?.getD 0)))) else (if i < 910 then (if i < 909 then (eval% (results[234]?.getD 0)) else (eval% (results[235]?.getD 0))) else (if i < 911 then (eval% (results[236]?.getD 0)) else (eval% (results[237]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block912 (i : ℕ) : ℕ := (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then (eval% (results[238]?.getD 0)) else (eval% (results[240]?.getD 0))) else (if i < 915 then (eval% (results[241]?.getD 0)) else (eval% (results[1139]?.getD 0)))) else (if i < 918 then (if i < 917 then (eval% (results[1140]?.getD 0)) else (eval% (results[692]?.getD 0))) else (if i < 919 then (eval% (results[473]?.getD 0)) else (eval% (results[1161]?.getD 0))))) else (if i < 924 then (if i < 922 then (if i < 921 then (eval% (results[1162]?.getD 0)) else (eval% (results[1183]?.getD 0))) else (if i < 923 then (eval% (results[1184]?.getD 0)) else (eval% (results[1205]?.getD 0)))) else (if i < 926 then (if i < 925 then (eval% (results[1206]?.getD 0)) else (eval% (results[387]?.getD 0))) else (if i < 927 then (eval% (results[1141]?.getD 0)) else (eval% (results[1142]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block928 (i : ℕ) : ℕ := (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then (eval% (results[693]?.getD 0)) else (eval% (results[474]?.getD 0))) else (if i < 931 then (eval% (results[1163]?.getD 0)) else (eval% (results[1164]?.getD 0)))) else (if i < 934 then (if i < 933 then (eval% (results[1185]?.getD 0)) else (eval% (results[1187]?.getD 0))) else (if i < 935 then (eval% (results[1207]?.getD 0)) else (eval% (results[1208]?.getD 0))))) else (if i < 940 then (if i < 938 then (if i < 937 then (eval% (results[388]?.getD 0)) else (eval% (results[1143]?.getD 0))) else (if i < 939 then (eval% (results[1144]?.getD 0)) else (eval% (results[694]?.getD 0)))) else (if i < 942 then (if i < 941 then (eval% (results[475]?.getD 0)) else (eval% (results[1165]?.getD 0))) else (if i < 943 then (eval% (results[1166]?.getD 0)) else (eval% (results[1189]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block944 (i : ℕ) : ℕ := (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then (eval% (results[1190]?.getD 0)) else (eval% (results[1209]?.getD 0))) else (if i < 947 then (eval% (results[1210]?.getD 0)) else (eval% (results[389]?.getD 0)))) else (if i < 950 then (if i < 949 then (eval% (results[1145]?.getD 0)) else (eval% (results[1146]?.getD 0))) else (if i < 951 then (eval% (results[695]?.getD 0)) else (eval% (results[476]?.getD 0))))) else (if i < 956 then (if i < 954 then (if i < 953 then (eval% (results[1167]?.getD 0)) else (eval% (results[1168]?.getD 0))) else (if i < 955 then (eval% (results[1191]?.getD 0)) else (eval% (results[1192]?.getD 0)))) else (if i < 958 then (if i < 957 then (eval% (results[1211]?.getD 0)) else (eval% (results[1212]?.getD 0))) else (if i < 959 then (eval% (results[390]?.getD 0)) else (eval% (results[1147]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block960 (i : ℕ) : ℕ := (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then (eval% (results[1148]?.getD 0)) else (eval% (results[696]?.getD 0))) else (if i < 963 then (eval% (results[477]?.getD 0)) else (eval% (results[1169]?.getD 0)))) else (if i < 966 then (if i < 965 then (eval% (results[1170]?.getD 0)) else (eval% (results[1193]?.getD 0))) else (if i < 967 then (eval% (results[1194]?.getD 0)) else (eval% (results[1213]?.getD 0))))) else (if i < 972 then (if i < 970 then (if i < 969 then (eval% (results[1214]?.getD 0)) else (eval% (results[391]?.getD 0))) else (if i < 971 then (eval% (results[1149]?.getD 0)) else (eval% (results[1150]?.getD 0)))) else (if i < 974 then (if i < 973 then (eval% (results[697]?.getD 0)) else (eval% (results[478]?.getD 0))) else (if i < 975 then (eval% (results[1171]?.getD 0)) else (eval% (results[1172]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block976 (i : ℕ) : ℕ := (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then (eval% (results[1186]?.getD 0)) else (eval% (results[1188]?.getD 0))) else (if i < 979 then (eval% (results[1215]?.getD 0)) else (eval% (results[1216]?.getD 0)))) else (if i < 982 then (if i < 981 then (eval% (results[392]?.getD 0)) else (eval% (results[1151]?.getD 0))) else (if i < 983 then (eval% (results[1152]?.getD 0)) else (eval% (results[681]?.getD 0))))) else (if i < 988 then (if i < 986 then (if i < 985 then (eval% (results[479]?.getD 0)) else (eval% (results[1173]?.getD 0))) else (if i < 987 then (eval% (results[1174]?.getD 0)) else (eval% (results[1195]?.getD 0)))) else (if i < 990 then (if i < 989 then (eval% (results[1196]?.getD 0)) else (eval% (results[1217]?.getD 0))) else (if i < 991 then (eval% (results[1218]?.getD 0)) else (eval% (results[393]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block992 (i : ℕ) : ℕ := (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then (eval% (results[1154]?.getD 0)) else (eval% (results[1155]?.getD 0))) else (if i < 995 then (eval% (results[698]?.getD 0)) else (eval% (results[480]?.getD 0)))) else (if i < 998 then (if i < 997 then (eval% (results[1175]?.getD 0)) else (eval% (results[1176]?.getD 0))) else (if i < 999 then (eval% (results[1197]?.getD 0)) else (eval% (results[1198]?.getD 0))))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then (eval% (results[1219]?.getD 0)) else (eval% (results[1220]?.getD 0))) else (if i < 1003 then (eval% (results[394]?.getD 0)) else (eval% (results[1156]?.getD 0)))) else (if i < 1006 then (if i < 1005 then (eval% (results[1157]?.getD 0)) else (eval% (results[688]?.getD 0))) else (if i < 1007 then (eval% (results[481]?.getD 0)) else (eval% (results[1177]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1008 (i : ℕ) : ℕ := (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then (eval% (results[1178]?.getD 0)) else (eval% (results[1199]?.getD 0))) else (if i < 1011 then (eval% (results[1200]?.getD 0)) else (eval% (results[1221]?.getD 0)))) else (if i < 1014 then (if i < 1013 then (eval% (results[1222]?.getD 0)) else (eval% (results[395]?.getD 0))) else (if i < 1015 then (eval% (results[1158]?.getD 0)) else (eval% (results[1159]?.getD 0))))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then (eval% (results[699]?.getD 0)) else (eval% (results[482]?.getD 0))) else (if i < 1019 then (eval% (results[1179]?.getD 0)) else (eval% (results[1180]?.getD 0)))) else (if i < 1022 then (if i < 1021 then (eval% (results[1201]?.getD 0)) else (eval% (results[1202]?.getD 0))) else (if i < 1023 then (eval% (results[1223]?.getD 0)) else (eval% (results[1224]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1024 (i : ℕ) : ℕ := (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then (eval% (results[396]?.getD 0)) else (eval% (results[1153]?.getD 0))) else (if i < 1027 then (eval% (results[1160]?.getD 0)) else (eval% (results[700]?.getD 0)))) else (if i < 1030 then (if i < 1029 then (eval% (results[483]?.getD 0)) else (eval% (results[1181]?.getD 0))) else (if i < 1031 then (eval% (results[1182]?.getD 0)) else (eval% (results[1203]?.getD 0))))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then (eval% (results[1204]?.getD 0)) else (eval% (results[1225]?.getD 0))) else (if i < 1035 then (eval% (results[1226]?.getD 0)) else (eval% (results[397]?.getD 0)))) else (if i < 1038 then (if i < 1037 then (eval% (results[1228]?.getD 0)) else (eval% (results[1229]?.getD 0))) else (if i < 1039 then (eval% (results[1562]?.getD 0)) else (eval% (results[494]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1040 (i : ℕ) : ℕ := (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then (eval% (results[1251]?.getD 0)) else (eval% (results[1254]?.getD 0))) else (if i < 1043 then (eval% (results[1280]?.getD 0)) else (eval% (results[1281]?.getD 0)))) else (if i < 1046 then (if i < 1045 then (eval% (results[1302]?.getD 0)) else (eval% (results[1303]?.getD 0))) else (if i < 1047 then (eval% (results[403]?.getD 0)) else (eval% (results[1231]?.getD 0))))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then (eval% (results[1234]?.getD 0)) else (eval% (results[1563]?.getD 0))) else (if i < 1051 then (eval% (results[495]?.getD 0)) else (eval% (results[1255]?.getD 0)))) else (if i < 1054 then (if i < 1053 then (eval% (results[1257]?.getD 0)) else (eval% (results[1282]?.getD 0))) else (if i < 1055 then (eval% (results[1283]?.getD 0)) else (eval% (results[1304]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1056 (i : ℕ) : ℕ := (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then (eval% (results[1305]?.getD 0)) else (eval% (results[404]?.getD 0))) else (if i < 1059 then (eval% (results[1235]?.getD 0)) else (eval% (results[1236]?.getD 0)))) else (if i < 1062 then (if i < 1061 then (eval% (results[1564]?.getD 0)) else (eval% (results[496]?.getD 0))) else (if i < 1063 then (eval% (results[1258]?.getD 0)) else (eval% (results[1259]?.getD 0))))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then (eval% (results[1284]?.getD 0)) else (eval% (results[1285]?.getD 0))) else (if i < 1067 then (eval% (results[1306]?.getD 0)) else (eval% (results[1307]?.getD 0)))) else (if i < 1070 then (if i < 1069 then (eval% (results[405]?.getD 0)) else (eval% (results[1237]?.getD 0))) else (if i < 1071 then (eval% (results[1238]?.getD 0)) else (eval% (results[1565]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1072 (i : ℕ) : ℕ := (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then (eval% (results[497]?.getD 0)) else (eval% (results[1252]?.getD 0))) else (if i < 1075 then (eval% (results[1260]?.getD 0)) else (eval% (results[1286]?.getD 0)))) else (if i < 1078 then (if i < 1077 then (eval% (results[1287]?.getD 0)) else (eval% (results[1308]?.getD 0))) else (if i < 1079 then (eval% (results[1309]?.getD 0)) else (eval% (results[406]?.getD 0))))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then (eval% (results[1239]?.getD 0)) else (eval% (results[1240]?.getD 0))) else (if i < 1083 then (eval% (results[1566]?.getD 0)) else (eval% (results[499]?.getD 0)))) else (if i < 1086 then (if i < 1085 then (eval% (results[1261]?.getD 0)) else (eval% (results[1262]?.getD 0))) else (if i < 1087 then (eval% (results[1288]?.getD 0)) else (eval% (results[1289]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1088 (i : ℕ) : ℕ := (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then (eval% (results[1310]?.getD 0)) else (eval% (results[1311]?.getD 0))) else (if i < 1091 then (eval% (results[407]?.getD 0)) else (eval% (results[1230]?.getD 0)))) else (if i < 1094 then (if i < 1093 then (eval% (results[1241]?.getD 0)) else (eval% (results[1567]?.getD 0))) else (if i < 1095 then (eval% (results[501]?.getD 0)) else (eval% (results[1263]?.getD 0))))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then (eval% (results[1264]?.getD 0)) else (eval% (results[1290]?.getD 0))) else (if i < 1099 then (eval% (results[1291]?.getD 0)) else (eval% (results[1312]?.getD 0)))) else (if i < 1102 then (if i < 1101 then (eval% (results[1313]?.getD 0)) else (eval% (results[408]?.getD 0))) else (if i < 1103 then (eval% (results[1242]?.getD 0)) else (eval% (results[1232]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1104 (i : ℕ) : ℕ := (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then (eval% (results[1568]?.getD 0)) else (eval% (results[502]?.getD 0))) else (if i < 1107 then (eval% (results[1265]?.getD 0)) else (eval% (results[1267]?.getD 0)))) else (if i < 1110 then (if i < 1109 then (eval% (results[1292]?.getD 0)) else (eval% (results[1293]?.getD 0))) else (if i < 1111 then (eval% (results[1314]?.getD 0)) else (eval% (results[1315]?.getD 0))))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then (eval% (results[409]?.getD 0)) else (eval% (results[1243]?.getD 0))) else (if i < 1115 then (eval% (results[1244]?.getD 0)) else (eval% (results[1569]?.getD 0)))) else (if i < 1118 then (if i < 1117 then (eval% (results[498]?.getD 0)) else (eval% (results[1266]?.getD 0))) else (if i < 1119 then (eval% (results[1268]?.getD 0)) else (eval% (results[1294]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1120 (i : ℕ) : ℕ := (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then (eval% (results[1295]?.getD 0)) else (eval% (results[1316]?.getD 0))) else (if i < 1123 then (eval% (results[1317]?.getD 0)) else (eval% (results[410]?.getD 0)))) else (if i < 1126 then (if i < 1125 then (eval% (results[1245]?.getD 0)) else (eval% (results[1246]?.getD 0))) else (if i < 1127 then (eval% (results[1570]?.getD 0)) else (eval% (results[503]?.getD 0))))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then (eval% (results[1269]?.getD 0)) else (eval% (results[1270]?.getD 0))) else (if i < 1131 then (eval% (results[1296]?.getD 0)) else (eval% (results[1297]?.getD 0)))) else (if i < 1134 then (if i < 1133 then (eval% (results[1318]?.getD 0)) else (eval% (results[1319]?.getD 0))) else (if i < 1135 then (eval% (results[411]?.getD 0)) else (eval% (results[1247]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1136 (i : ℕ) : ℕ := (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then (eval% (results[1233]?.getD 0)) else (eval% (results[1571]?.getD 0))) else (if i < 1139 then (eval% (results[504]?.getD 0)) else (eval% (results[1271]?.getD 0)))) else (if i < 1142 then (if i < 1141 then (eval% (results[1256]?.getD 0)) else (eval% (results[1298]?.getD 0))) else (if i < 1143 then (eval% (results[1299]?.getD 0)) else (eval% (results[1320]?.getD 0))))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then (eval% (results[1321]?.getD 0)) else (eval% (results[412]?.getD 0))) else (if i < 1147 then (eval% (results[1248]?.getD 0)) else (eval% (results[1249]?.getD 0)))) else (if i < 1150 then (if i < 1149 then (eval% (results[1572]?.getD 0)) else (eval% (results[500]?.getD 0))) else (if i < 1151 then (eval% (results[1272]?.getD 0)) else (eval% (results[1253]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1152 (i : ℕ) : ℕ := (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then (eval% (results[1300]?.getD 0)) else (eval% (results[1301]?.getD 0))) else (if i < 1155 then (eval% (results[1322]?.getD 0)) else (eval% (results[1323]?.getD 0)))) else (if i < 1158 then (if i < 1157 then (eval% (results[413]?.getD 0)) else (eval% (results[1324]?.getD 0))) else (if i < 1159 then (eval% (results[1325]?.getD 0)) else (eval% (results[711]?.getD 0))))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then (eval% (results[507]?.getD 0)) else (eval% (results[1346]?.getD 0))) else (if i < 1163 then (eval% (results[1347]?.getD 0)) else (eval% (results[1368]?.getD 0)))) else (if i < 1166 then (if i < 1165 then (eval% (results[1369]?.getD 0)) else (eval% (results[1390]?.getD 0))) else (if i < 1167 then (eval% (results[1391]?.getD 0)) else (eval% (results[419]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1168 (i : ℕ) : ℕ := (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then (eval% (results[1326]?.getD 0)) else (eval% (results[1327]?.getD 0))) else (if i < 1171 then (eval% (results[712]?.getD 0)) else (eval% (results[508]?.getD 0)))) else (if i < 1174 then (if i < 1173 then (eval% (results[1348]?.getD 0)) else (eval% (results[1349]?.getD 0))) else (if i < 1175 then (eval% (results[1370]?.getD 0)) else (eval% (results[1371]?.getD 0))))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then (eval% (results[1392]?.getD 0)) else (eval% (results[1393]?.getD 0))) else (if i < 1179 then (eval% (results[420]?.getD 0)) else (eval% (results[1328]?.getD 0)))) else (if i < 1182 then (if i < 1181 then (eval% (results[1329]?.getD 0)) else (eval% (results[713]?.getD 0))) else (if i < 1183 then (eval% (results[509]?.getD 0)) else (eval% (results[1350]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1184 (i : ℕ) : ℕ := (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then (eval% (results[1351]?.getD 0)) else (eval% (results[1372]?.getD 0))) else (if i < 1187 then (eval% (results[1373]?.getD 0)) else (eval% (results[1394]?.getD 0)))) else (if i < 1190 then (if i < 1189 then (eval% (results[1395]?.getD 0)) else (eval% (results[421]?.getD 0))) else (if i < 1191 then (eval% (results[1330]?.getD 0)) else (eval% (results[1331]?.getD 0))))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then (eval% (results[714]?.getD 0)) else (eval% (results[510]?.getD 0))) else (if i < 1195 then (eval% (results[1352]?.getD 0)) else (eval% (results[1353]?.getD 0)))) else (if i < 1198 then (if i < 1197 then (eval% (results[1374]?.getD 0)) else (eval% (results[1375]?.getD 0))) else (if i < 1199 then (eval% (results[1396]?.getD 0)) else (eval% (results[1397]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1200 (i : ℕ) : ℕ := (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then (eval% (results[422]?.getD 0)) else (eval% (results[1332]?.getD 0))) else (if i < 1203 then (eval% (results[1333]?.getD 0)) else (eval% (results[715]?.getD 0)))) else (if i < 1206 then (if i < 1205 then (eval% (results[511]?.getD 0)) else (eval% (results[1354]?.getD 0))) else (if i < 1207 then (eval% (results[1355]?.getD 0)) else (eval% (results[1376]?.getD 0))))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then (eval% (results[1377]?.getD 0)) else (eval% (results[1398]?.getD 0))) else (if i < 1211 then (eval% (results[1399]?.getD 0)) else (eval% (results[423]?.getD 0)))) else (if i < 1214 then (if i < 1213 then (eval% (results[1334]?.getD 0)) else (eval% (results[1335]?.getD 0))) else (if i < 1215 then (eval% (results[716]?.getD 0)) else (eval% (results[512]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1216 (i : ℕ) : ℕ := (if i < 1224 then (if i < 1220 then (if i < 1218 then (if i < 1217 then (eval% (results[1356]?.getD 0)) else (eval% (results[1357]?.getD 0))) else (if i < 1219 then (eval% (results[1378]?.getD 0)) else (eval% (results[1379]?.getD 0)))) else (if i < 1222 then (if i < 1221 then (eval% (results[1400]?.getD 0)) else (eval% (results[1401]?.getD 0))) else (if i < 1223 then (eval% (results[424]?.getD 0)) else (eval% (results[1336]?.getD 0))))) else (if i < 1228 then (if i < 1226 then (if i < 1225 then (eval% (results[1337]?.getD 0)) else (eval% (results[717]?.getD 0))) else (if i < 1227 then (eval% (results[513]?.getD 0)) else (eval% (results[1358]?.getD 0)))) else (if i < 1230 then (if i < 1229 then (eval% (results[1359]?.getD 0)) else (eval% (results[1380]?.getD 0))) else (if i < 1231 then (eval% (results[1381]?.getD 0)) else (eval% (results[1402]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1232 (i : ℕ) : ℕ := (if i < 1240 then (if i < 1236 then (if i < 1234 then (if i < 1233 then (eval% (results[1403]?.getD 0)) else (eval% (results[425]?.getD 0))) else (if i < 1235 then (eval% (results[1338]?.getD 0)) else (eval% (results[1339]?.getD 0)))) else (if i < 1238 then (if i < 1237 then (eval% (results[718]?.getD 0)) else (eval% (results[514]?.getD 0))) else (if i < 1239 then (eval% (results[1360]?.getD 0)) else (eval% (results[1361]?.getD 0))))) else (if i < 1244 then (if i < 1242 then (if i < 1241 then (eval% (results[1382]?.getD 0)) else (eval% (results[1383]?.getD 0))) else (if i < 1243 then (eval% (results[1404]?.getD 0)) else (eval% (results[1405]?.getD 0)))) else (if i < 1246 then (if i < 1245 then (eval% (results[426]?.getD 0)) else (eval% (results[1340]?.getD 0))) else (if i < 1247 then (eval% (results[1341]?.getD 0)) else (eval% (results[719]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1248 (i : ℕ) : ℕ := (if i < 1256 then (if i < 1252 then (if i < 1250 then (if i < 1249 then (eval% (results[515]?.getD 0)) else (eval% (results[1362]?.getD 0))) else (if i < 1251 then (eval% (results[1363]?.getD 0)) else (eval% (results[1384]?.getD 0)))) else (if i < 1254 then (if i < 1253 then (eval% (results[1385]?.getD 0)) else (eval% (results[1406]?.getD 0))) else (if i < 1255 then (eval% (results[1407]?.getD 0)) else (eval% (results[427]?.getD 0))))) else (if i < 1260 then (if i < 1258 then (if i < 1257 then (eval% (results[1342]?.getD 0)) else (eval% (results[1343]?.getD 0))) else (if i < 1259 then (eval% (results[720]?.getD 0)) else (eval% (results[516]?.getD 0)))) else (if i < 1262 then (if i < 1261 then (eval% (results[1364]?.getD 0)) else (eval% (results[1365]?.getD 0))) else (if i < 1263 then (eval% (results[1386]?.getD 0)) else (eval% (results[1387]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1264 (i : ℕ) : ℕ := (if i < 1272 then (if i < 1268 then (if i < 1266 then (if i < 1265 then (eval% (results[1408]?.getD 0)) else (eval% (results[1409]?.getD 0))) else (if i < 1267 then (eval% (results[428]?.getD 0)) else (eval% (results[1344]?.getD 0)))) else (if i < 1270 then (if i < 1269 then (eval% (results[1345]?.getD 0)) else (eval% (results[721]?.getD 0))) else (if i < 1271 then (eval% (results[517]?.getD 0)) else (eval% (results[1366]?.getD 0))))) else (if i < 1276 then (if i < 1274 then (if i < 1273 then (eval% (results[1367]?.getD 0)) else (eval% (results[1388]?.getD 0))) else (if i < 1275 then (eval% (results[1389]?.getD 0)) else (eval% (results[1410]?.getD 0)))) else (if i < 1278 then (if i < 1277 then (eval% (results[1411]?.getD 0)) else (eval% (results[429]?.getD 0))) else (if i < 1279 then (eval% (results[1412]?.getD 0)) else (eval% (results[1413]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1280 (i : ℕ) : ℕ := (if i < 1288 then (if i < 1284 then (if i < 1282 then (if i < 1281 then (eval% (results[735]?.getD 0)) else (eval% (results[528]?.getD 0))) else (if i < 1283 then (eval% (results[875]?.getD 0)) else (eval% (results[876]?.getD 0)))) else (if i < 1286 then (if i < 1285 then (eval% (results[1434]?.getD 0)) else (eval% (results[1435]?.getD 0))) else (if i < 1287 then (eval% (results[1456]?.getD 0)) else (eval% (results[1457]?.getD 0))))) else (if i < 1292 then (if i < 1290 then (if i < 1289 then (eval% (results[435]?.getD 0)) else (eval% (results[1414]?.getD 0))) else (if i < 1291 then (eval% (results[1415]?.getD 0)) else (eval% (results[728]?.getD 0)))) else (if i < 1294 then (if i < 1293 then (eval% (results[529]?.getD 0)) else (eval% (results[877]?.getD 0))) else (if i < 1295 then (eval% (results[879]?.getD 0)) else (eval% (results[1436]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1296 (i : ℕ) : ℕ := (if i < 1304 then (if i < 1300 then (if i < 1298 then (if i < 1297 then (eval% (results[1437]?.getD 0)) else (eval% (results[1458]?.getD 0))) else (if i < 1299 then (eval% (results[1459]?.getD 0)) else (eval% (results[436]?.getD 0)))) else (if i < 1302 then (if i < 1301 then (eval% (results[1416]?.getD 0)) else (eval% (results[1417]?.getD 0))) else (if i < 1303 then (eval% (results[736]?.getD 0)) else (eval% (results[530]?.getD 0))))) else (if i < 1308 then (if i < 1306 then (if i < 1305 then (eval% (results[880]?.getD 0)) else (eval% (results[881]?.getD 0))) else (if i < 1307 then (eval% (results[1438]?.getD 0)) else (eval% (results[1439]?.getD 0)))) else (if i < 1310 then (if i < 1309 then (eval% (results[1460]?.getD 0)) else (eval% (results[1461]?.getD 0))) else (if i < 1311 then (eval% (results[437]?.getD 0)) else (eval% (results[1418]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1312 (i : ℕ) : ℕ := (if i < 1320 then (if i < 1316 then (if i < 1314 then (if i < 1313 then (eval% (results[1419]?.getD 0)) else (eval% (results[737]?.getD 0))) else (if i < 1315 then (eval% (results[531]?.getD 0)) else (eval% (results[882]?.getD 0)))) else (if i < 1318 then (if i < 1317 then (eval% (results[883]?.getD 0)) else (eval% (results[1440]?.getD 0))) else (if i < 1319 then (eval% (results[1441]?.getD 0)) else (eval% (results[1462]?.getD 0))))) else (if i < 1324 then (if i < 1322 then (if i < 1321 then (eval% (results[1464]?.getD 0)) else (eval% (results[438]?.getD 0))) else (if i < 1323 then (eval% (results[1420]?.getD 0)) else (eval% (results[1421]?.getD 0)))) else (if i < 1326 then (if i < 1325 then (eval% (results[723]?.getD 0)) else (eval% (results[532]?.getD 0))) else (if i < 1327 then (eval% (results[878]?.getD 0)) else (eval% (results[884]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1328 (i : ℕ) : ℕ := (if i < 1336 then (if i < 1332 then (if i < 1330 then (if i < 1329 then (eval% (results[1442]?.getD 0)) else (eval% (results[1443]?.getD 0))) else (if i < 1331 then (eval% (results[1465]?.getD 0)) else (eval% (results[1466]?.getD 0)))) else (if i < 1334 then (if i < 1333 then (eval% (results[439]?.getD 0)) else (eval% (results[1422]?.getD 0))) else (if i < 1335 then (eval% (results[1423]?.getD 0)) else (eval% (results[738]?.getD 0))))) else (if i < 1340 then (if i < 1338 then (if i < 1337 then (eval% (results[533]?.getD 0)) else (eval% (results[885]?.getD 0))) else (if i < 1339 then (eval% (results[886]?.getD 0)) else (eval% (results[1444]?.getD 0)))) else (if i < 1342 then (if i < 1341 then (eval% (results[1445]?.getD 0)) else (eval% (results[1467]?.getD 0))) else (if i < 1343 then (eval% (results[1468]?.getD 0)) else (eval% (results[440]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1344 (i : ℕ) : ℕ := (if i < 1352 then (if i < 1348 then (if i < 1346 then (if i < 1345 then (eval% (results[1424]?.getD 0)) else (eval% (results[1425]?.getD 0))) else (if i < 1347 then (eval% (results[726]?.getD 0)) else (eval% (results[535]?.getD 0)))) else (if i < 1350 then (if i < 1349 then (eval% (results[887]?.getD 0)) else (eval% (results[888]?.getD 0))) else (if i < 1351 then (eval% (results[1446]?.getD 0)) else (eval% (results[1447]?.getD 0))))) else (if i < 1356 then (if i < 1354 then (if i < 1353 then (eval% (results[1469]?.getD 0)) else (eval% (results[1470]?.getD 0))) else (if i < 1355 then (eval% (results[441]?.getD 0)) else (eval% (results[1426]?.getD 0)))) else (if i < 1358 then (if i < 1357 then (eval% (results[1427]?.getD 0)) else (eval% (results[739]?.getD 0))) else (if i < 1359 then (eval% (results[534]?.getD 0)) else (eval% (results[889]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1360 (i : ℕ) : ℕ := (if i < 1368 then (if i < 1364 then (if i < 1362 then (if i < 1361 then (eval% (results[890]?.getD 0)) else (eval% (results[1448]?.getD 0))) else (if i < 1363 then (eval% (results[1449]?.getD 0)) else (eval% (results[1463]?.getD 0)))) else (if i < 1366 then (if i < 1365 then (eval% (results[1471]?.getD 0)) else (eval% (results[442]?.getD 0))) else (if i < 1367 then (eval% (results[1428]?.getD 0)) else (eval% (results[1429]?.getD 0))))) else (if i < 1372 then (if i < 1370 then (if i < 1369 then (eval% (results[740]?.getD 0)) else (eval% (results[536]?.getD 0))) else (if i < 1371 then (eval% (results[891]?.getD 0)) else (eval% (results[892]?.getD 0)))) else (if i < 1374 then (if i < 1373 then (eval% (results[1450]?.getD 0)) else (eval% (results[1451]?.getD 0))) else (if i < 1375 then (eval% (results[1472]?.getD 0)) else (eval% (results[1473]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1376 (i : ℕ) : ℕ := (if i < 1384 then (if i < 1380 then (if i < 1378 then (if i < 1377 then (eval% (results[443]?.getD 0)) else (eval% (results[1430]?.getD 0))) else (if i < 1379 then (eval% (results[1431]?.getD 0)) else (eval% (results[741]?.getD 0)))) else (if i < 1382 then (if i < 1381 then (eval% (results[537]?.getD 0)) else (eval% (results[893]?.getD 0))) else (if i < 1383 then (eval% (results[894]?.getD 0)) else (eval% (results[1452]?.getD 0))))) else (if i < 1388 then (if i < 1386 then (if i < 1385 then (eval% (results[1453]?.getD 0)) else (eval% (results[1474]?.getD 0))) else (if i < 1387 then (eval% (results[1475]?.getD 0)) else (eval% (results[444]?.getD 0)))) else (if i < 1390 then (if i < 1389 then (eval% (results[1432]?.getD 0)) else (eval% (results[1433]?.getD 0))) else (if i < 1391 then (eval% (results[742]?.getD 0)) else (eval% (results[538]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1392 (i : ℕ) : ℕ := (if i < 1400 then (if i < 1396 then (if i < 1394 then (if i < 1393 then (eval% (results[895]?.getD 0)) else (eval% (results[896]?.getD 0))) else (if i < 1395 then (eval% (results[1454]?.getD 0)) else (eval% (results[1455]?.getD 0)))) else (if i < 1398 then (if i < 1397 then (eval% (results[1476]?.getD 0)) else (eval% (results[1477]?.getD 0))) else (if i < 1399 then (eval% (results[445]?.getD 0)) else (eval% (results[764]?.getD 0))))) else (if i < 1404 then (if i < 1402 then (if i < 1401 then (eval% (results[765]?.getD 0)) else (eval% (results[754]?.getD 0))) else (if i < 1403 then (eval% (results[549]?.getD 0)) else (eval% (results[1478]?.getD 0)))) else (if i < 1406 then (if i < 1405 then (eval% (results[1479]?.getD 0)) else (eval% (results[1500]?.getD 0))) else (if i < 1407 then (eval% (results[1501]?.getD 0)) else (eval% (results[1522]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1408 (i : ℕ) : ℕ := (if i < 1416 then (if i < 1412 then (if i < 1410 then (if i < 1409 then (eval% (results[1523]?.getD 0)) else (eval% (results[451]?.getD 0))) else (if i < 1411 then (eval% (results[766]?.getD 0)) else (eval% (results[767]?.getD 0)))) else (if i < 1414 then (if i < 1413 then (eval% (results[755]?.getD 0)) else (eval% (results[550]?.getD 0))) else (if i < 1415 then (eval% (results[1480]?.getD 0)) else (eval% (results[1481]?.getD 0))))) else (if i < 1420 then (if i < 1418 then (if i < 1417 then (eval% (results[1502]?.getD 0)) else (eval% (results[1503]?.getD 0))) else (if i < 1419 then (eval% (results[1524]?.getD 0)) else (eval% (results[1525]?.getD 0)))) else (if i < 1422 then (if i < 1421 then (eval% (results[452]?.getD 0)) else (eval% (results[768]?.getD 0))) else (if i < 1423 then (eval% (results[769]?.getD 0)) else (eval% (results[756]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1424 (i : ℕ) : ℕ := (if i < 1432 then (if i < 1428 then (if i < 1426 then (if i < 1425 then (eval% (results[551]?.getD 0)) else (eval% (results[1482]?.getD 0))) else (if i < 1427 then (eval% (results[1483]?.getD 0)) else (eval% (results[1504]?.getD 0)))) else (if i < 1430 then (if i < 1429 then (eval% (results[1505]?.getD 0)) else (eval% (results[1526]?.getD 0))) else (if i < 1431 then (eval% (results[1527]?.getD 0)) else (eval% (results[453]?.getD 0))))) else (if i < 1436 then (if i < 1434 then (if i < 1433 then (eval% (results[770]?.getD 0)) else (eval% (results[771]?.getD 0))) else (if i < 1435 then (eval% (results[757]?.getD 0)) else (eval% (results[553]?.getD 0)))) else (if i < 1438 then (if i < 1437 then (eval% (results[1484]?.getD 0)) else (eval% (results[1485]?.getD 0))) else (if i < 1439 then (eval% (results[1506]?.getD 0)) else (eval% (results[1507]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1440 (i : ℕ) : ℕ := (if i < 1448 then (if i < 1444 then (if i < 1442 then (if i < 1441 then (eval% (results[1528]?.getD 0)) else (eval% (results[1529]?.getD 0))) else (if i < 1443 then (eval% (results[454]?.getD 0)) else (eval% (results[772]?.getD 0)))) else (if i < 1446 then (if i < 1445 then (eval% (results[773]?.getD 0)) else (eval% (results[758]?.getD 0))) else (if i < 1447 then (eval% (results[554]?.getD 0)) else (eval% (results[1486]?.getD 0))))) else (if i < 1452 then (if i < 1450 then (if i < 1449 then (eval% (results[1487]?.getD 0)) else (eval% (results[1508]?.getD 0))) else (if i < 1451 then (eval% (results[1509]?.getD 0)) else (eval% (results[1530]?.getD 0)))) else (if i < 1454 then (if i < 1453 then (eval% (results[1531]?.getD 0)) else (eval% (results[455]?.getD 0))) else (if i < 1455 then (eval% (results[774]?.getD 0)) else (eval% (results[775]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1456 (i : ℕ) : ℕ := (if i < 1464 then (if i < 1460 then (if i < 1458 then (if i < 1457 then (eval% (results[759]?.getD 0)) else (eval% (results[555]?.getD 0))) else (if i < 1459 then (eval% (results[1488]?.getD 0)) else (eval% (results[1489]?.getD 0)))) else (if i < 1462 then (if i < 1461 then (eval% (results[1510]?.getD 0)) else (eval% (results[1511]?.getD 0))) else (if i < 1463 then (eval% (results[1532]?.getD 0)) else (eval% (results[1533]?.getD 0))))) else (if i < 1468 then (if i < 1466 then (if i < 1465 then (eval% (results[456]?.getD 0)) else (eval% (results[776]?.getD 0))) else (if i < 1467 then (eval% (results[777]?.getD 0)) else (eval% (results[753]?.getD 0)))) else (if i < 1470 then (if i < 1469 then (eval% (results[557]?.getD 0)) else (eval% (results[1490]?.getD 0))) else (if i < 1471 then (eval% (results[1491]?.getD 0)) else (eval% (results[1512]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1472 (i : ℕ) : ℕ := (if i < 1480 then (if i < 1476 then (if i < 1474 then (if i < 1473 then (eval% (results[1513]?.getD 0)) else (eval% (results[1534]?.getD 0))) else (if i < 1475 then (eval% (results[1535]?.getD 0)) else (eval% (results[457]?.getD 0)))) else (if i < 1478 then (if i < 1477 then (eval% (results[778]?.getD 0)) else (eval% (results[779]?.getD 0))) else (if i < 1479 then (eval% (results[760]?.getD 0)) else (eval% (results[556]?.getD 0))))) else (if i < 1484 then (if i < 1482 then (if i < 1481 then (eval% (results[1492]?.getD 0)) else (eval% (results[1493]?.getD 0))) else (if i < 1483 then (eval% (results[1514]?.getD 0)) else (eval% (results[1515]?.getD 0)))) else (if i < 1486 then (if i < 1485 then (eval% (results[1536]?.getD 0)) else (eval% (results[1537]?.getD 0))) else (if i < 1487 then (eval% (results[458]?.getD 0)) else (eval% (results[780]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1488 (i : ℕ) : ℕ := (if i < 1496 then (if i < 1492 then (if i < 1490 then (if i < 1489 then (eval% (results[781]?.getD 0)) else (eval% (results[761]?.getD 0))) else (if i < 1491 then (eval% (results[558]?.getD 0)) else (eval% (results[1494]?.getD 0)))) else (if i < 1494 then (if i < 1493 then (eval% (results[1495]?.getD 0)) else (eval% (results[1516]?.getD 0))) else (if i < 1495 then (eval% (results[1517]?.getD 0)) else (eval% (results[1538]?.getD 0))))) else (if i < 1500 then (if i < 1498 then (if i < 1497 then (eval% (results[1539]?.getD 0)) else (eval% (results[459]?.getD 0))) else (if i < 1499 then (eval% (results[782]?.getD 0)) else (eval% (results[783]?.getD 0)))) else (if i < 1502 then (if i < 1501 then (eval% (results[762]?.getD 0)) else (eval% (results[552]?.getD 0))) else (if i < 1503 then (eval% (results[1496]?.getD 0)) else (eval% (results[1497]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1504 (i : ℕ) : ℕ := (if i < 1512 then (if i < 1508 then (if i < 1506 then (if i < 1505 then (eval% (results[1518]?.getD 0)) else (eval% (results[1519]?.getD 0))) else (if i < 1507 then (eval% (results[1540]?.getD 0)) else (eval% (results[1541]?.getD 0)))) else (if i < 1510 then (if i < 1509 then (eval% (results[460]?.getD 0)) else (eval% (results[784]?.getD 0))) else (if i < 1511 then (eval% (results[785]?.getD 0)) else (eval% (results[763]?.getD 0))))) else (if i < 1516 then (if i < 1514 then (if i < 1513 then (eval% (results[559]?.getD 0)) else (eval% (results[1498]?.getD 0))) else (if i < 1515 then (eval% (results[1499]?.getD 0)) else (eval% (results[1520]?.getD 0)))) else (if i < 1518 then (if i < 1517 then (eval% (results[1521]?.getD 0)) else (eval% (results[1542]?.getD 0))) else (if i < 1519 then (eval% (results[1543]?.getD 0)) else (eval% (results[461]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1520 (i : ℕ) : ℕ := (if i < 1528 then (if i < 1524 then (if i < 1522 then (if i < 1521 then (eval% (results[269]?.getD 0)) else (eval% (results[252]?.getD 0))) else (if i < 1523 then (eval% (results[289]?.getD 0)) else (eval% (results[274]?.getD 0)))) else (if i < 1526 then (if i < 1525 then (eval% (results[345]?.getD 0)) else (eval% (results[319]?.getD 0))) else (if i < 1527 then (eval% (results[361]?.getD 0)) else (eval% (results[324]?.getD 0))))) else (if i < 1532 then (if i < 1530 then (if i < 1529 then (eval% (results[378]?.getD 0)) else (eval% (results[329]?.getD 0))) else (if i < 1531 then (eval% (results[247]?.getD 0)) else (eval% (results[270]?.getD 0)))) else (if i < 1534 then (if i < 1533 then (eval% (results[253]?.getD 0)) else (eval% (results[290]?.getD 0))) else (if i < 1535 then (eval% (results[275]?.getD 0)) else (eval% (results[346]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1536 (i : ℕ) : ℕ := (if i < 1544 then (if i < 1540 then (if i < 1538 then (if i < 1537 then (eval% (results[320]?.getD 0)) else (eval% (results[362]?.getD 0))) else (if i < 1539 then (eval% (results[325]?.getD 0)) else (eval% (results[374]?.getD 0)))) else (if i < 1542 then (if i < 1541 then (eval% (results[330]?.getD 0)) else (eval% (results[248]?.getD 0))) else (if i < 1543 then (eval% (results[265]?.getD 0)) else (eval% (results[254]?.getD 0))))) else (if i < 1548 then (if i < 1546 then (if i < 1545 then (eval% (results[291]?.getD 0)) else (eval% (results[276]?.getD 0))) else (if i < 1547 then (eval% (results[347]?.getD 0)) else (eval% (results[321]?.getD 0)))) else (if i < 1550 then (if i < 1549 then (eval% (results[363]?.getD 0)) else (eval% (results[326]?.getD 0))) else (if i < 1551 then (eval% (results[379]?.getD 0)) else (eval% (results[331]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1552 (i : ℕ) : ℕ := (if i < 1560 then (if i < 1556 then (if i < 1554 then (if i < 1553 then (eval% (results[249]?.getD 0)) else (eval% (results[271]?.getD 0))) else (if i < 1555 then (eval% (results[255]?.getD 0)) else (eval% (results[292]?.getD 0)))) else (if i < 1558 then (if i < 1557 then (eval% (results[277]?.getD 0)) else (eval% (results[348]?.getD 0))) else (if i < 1559 then (eval% (results[322]?.getD 0)) else (eval% (results[364]?.getD 0))))) else (if i < 1564 then (if i < 1562 then (if i < 1561 then (eval% (results[327]?.getD 0)) else (eval% (results[380]?.getD 0))) else (if i < 1563 then (eval% (results[332]?.getD 0)) else (eval% (results[250]?.getD 0)))) else (if i < 1566 then (if i < 1565 then (eval% (results[272]?.getD 0)) else (eval% (results[256]?.getD 0))) else (if i < 1567 then (eval% (results[293]?.getD 0)) else (eval% (results[278]?.getD 0))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def block1568 (i : ℕ) : ℕ := (if i < 1571 then (if i < 1569 then (eval% (results[349]?.getD 0)) else (if i < 1570 then (eval% (results[323]?.getD 0)) else (eval% (results[365]?.getD 0)))) else (if i < 1573 then (if i < 1572 then (eval% (results[328]?.getD 0)) else (eval% (results[381]?.getD 0))) else (if i < 1574 then (eval% (results[333]?.getD 0)) else (eval% (results[251]?.getD 0)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def value (i : ℕ) : ℕ := (if i < 784 then (if i < 384 then (if i < 192 then (if i < 96 then (if i < 48 then (if i < 16 then block0 i else (if i < 32 then block16 i else block32 i)) else (if i < 64 then block48 i else (if i < 80 then block64 i else block80 i))) else (if i < 144 then (if i < 112 then block96 i else (if i < 128 then block112 i else block128 i)) else (if i < 160 then block144 i else (if i < 176 then block160 i else block176 i)))) else (if i < 288 then (if i < 240 then (if i < 208 then block192 i else (if i < 224 then block208 i else block224 i)) else (if i < 256 then block240 i else (if i < 272 then block256 i else block272 i))) else (if i < 336 then (if i < 304 then block288 i else (if i < 320 then block304 i else block320 i)) else (if i < 352 then block336 i else (if i < 368 then block352 i else block368 i))))) else (if i < 576 then (if i < 480 then (if i < 432 then (if i < 400 then block384 i else (if i < 416 then block400 i else block416 i)) else (if i < 448 then block432 i else (if i < 464 then block448 i else block464 i))) else (if i < 528 then (if i < 496 then block480 i else (if i < 512 then block496 i else block512 i)) else (if i < 544 then block528 i else (if i < 560 then block544 i else block560 i)))) else (if i < 672 then (if i < 624 then (if i < 592 then block576 i else (if i < 608 then block592 i else block608 i)) else (if i < 640 then block624 i else (if i < 656 then block640 i else block656 i))) else (if i < 720 then (if i < 688 then block672 i else (if i < 704 then block688 i else block704 i)) else (if i < 752 then (if i < 736 then block720 i else block736 i) else (if i < 768 then block752 i else block768 i)))))) else (if i < 1184 then (if i < 976 then (if i < 880 then (if i < 832 then (if i < 800 then block784 i else (if i < 816 then block800 i else block816 i)) else (if i < 848 then block832 i else (if i < 864 then block848 i else block864 i))) else (if i < 928 then (if i < 896 then block880 i else (if i < 912 then block896 i else block912 i)) else (if i < 944 then block928 i else (if i < 960 then block944 i else block960 i)))) else (if i < 1072 then (if i < 1024 then (if i < 992 then block976 i else (if i < 1008 then block992 i else block1008 i)) else (if i < 1040 then block1024 i else (if i < 1056 then block1040 i else block1056 i))) else (if i < 1120 then (if i < 1088 then block1072 i else (if i < 1104 then block1088 i else block1104 i)) else (if i < 1152 then (if i < 1136 then block1120 i else block1136 i) else (if i < 1168 then block1152 i else block1168 i))))) else (if i < 1376 then (if i < 1280 then (if i < 1232 then (if i < 1200 then block1184 i else (if i < 1216 then block1200 i else block1216 i)) else (if i < 1248 then block1232 i else (if i < 1264 then block1248 i else block1264 i))) else (if i < 1328 then (if i < 1296 then block1280 i else (if i < 1312 then block1296 i else block1312 i)) else (if i < 1344 then block1328 i else (if i < 1360 then block1344 i else block1360 i)))) else (if i < 1472 then (if i < 1424 then (if i < 1392 then block1376 i else (if i < 1408 then block1392 i else block1408 i)) else (if i < 1440 then block1424 i else (if i < 1456 then block1440 i else block1456 i))) else (if i < 1520 then (if i < 1488 then block1472 i else (if i < 1504 then block1488 i else block1504 i)) else (if i < 1552 then (if i < 1536 then block1520 i else block1536 i) else (if i < 1568 then block1552 i else block1568 i)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def data : Data := ⟨xr,xc,y,z,value,(fun t j => value (13+t*11+j)),
  fun t k => value (794+t*11+k)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def address (r : ℕ) : Bool := valid data 1573 0 71 (r/121) (r/11%11) (r%11) r
end ResearchVerification.Friedland.SquareH2.SparseCell11

end
section
namespace ResearchVerification.Friedland.SquareH2.SparseCell11
open _root_.Friedland.Word.Multiplication.Sparse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0 : ∀ j : Fin 8,address ((0*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1 : ∀ j : Fin 8,address ((1*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2 : ∀ j : Fin 8,address ((2*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3 : ∀ j : Fin 8,address ((3*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4 : ∀ j : Fin 8,address ((4*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5 : ∀ j : Fin 8,address ((5*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6 : ∀ j : Fin 8,address ((6*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7 : ∀ j : Fin 8,address ((7*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8 : ∀ j : Fin 8,address ((8*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9 : ∀ j : Fin 8,address ((9*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10 : ∀ j : Fin 8,address ((10*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11 : ∀ j : Fin 8,address ((11*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12 : ∀ j : Fin 8,address ((12*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13 : ∀ j : Fin 8,address ((13*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14 : ∀ j : Fin 8,address ((14*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15 : ∀ j : Fin 8,address ((15*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16 : ∀ j : Fin 8,address ((16*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17 : ∀ j : Fin 8,address ((17*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18 : ∀ j : Fin 8,address ((18*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19 : ∀ j : Fin 8,address ((19*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20 : ∀ j : Fin 8,address ((20*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21 : ∀ j : Fin 8,address ((21*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22 : ∀ j : Fin 8,address ((22*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23 : ∀ j : Fin 8,address ((23*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24 : ∀ j : Fin 8,address ((24*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25 : ∀ j : Fin 8,address ((25*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26 : ∀ j : Fin 8,address ((26*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27 : ∀ j : Fin 8,address ((27*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28 : ∀ j : Fin 8,address ((28*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29 : ∀ j : Fin 8,address ((29*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30 : ∀ j : Fin 8,address ((30*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31 : ∀ j : Fin 8,address ((31*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32 : ∀ j : Fin 8,address ((32*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33 : ∀ j : Fin 8,address ((33*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34 : ∀ j : Fin 8,address ((34*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35 : ∀ j : Fin 8,address ((35*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36 : ∀ j : Fin 8,address ((36*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37 : ∀ j : Fin 8,address ((37*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38 : ∀ j : Fin 8,address ((38*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39 : ∀ j : Fin 8,address ((39*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40 : ∀ j : Fin 8,address ((40*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41 : ∀ j : Fin 8,address ((41*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42 : ∀ j : Fin 8,address ((42*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43 : ∀ j : Fin 8,address ((43*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44 : ∀ j : Fin 8,address ((44*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45 : ∀ j : Fin 8,address ((45*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46 : ∀ j : Fin 8,address ((46*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47 : ∀ j : Fin 8,address ((47*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48 : ∀ j : Fin 8,address ((48*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49 : ∀ j : Fin 8,address ((49*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50 : ∀ j : Fin 8,address ((50*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51 : ∀ j : Fin 8,address ((51*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52 : ∀ j : Fin 8,address ((52*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53 : ∀ j : Fin 8,address ((53*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54 : ∀ j : Fin 8,address ((54*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55 : ∀ j : Fin 8,address ((55*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56 : ∀ j : Fin 8,address ((56*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57 : ∀ j : Fin 8,address ((57*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58 : ∀ j : Fin 8,address ((58*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59 : ∀ j : Fin 8,address ((59*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60 : ∀ j : Fin 8,address ((60*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61 : ∀ j : Fin 8,address ((61*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62 : ∀ j : Fin 8,address ((62*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63 : ∀ j : Fin 8,address ((63*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part64 : ∀ j : Fin 8,address ((64*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part65 : ∀ j : Fin 8,address ((65*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part66 : ∀ j : Fin 8,address ((66*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part67 : ∀ j : Fin 8,address ((67*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part68 : ∀ j : Fin 8,address ((68*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part69 : ∀ j : Fin 8,address ((69*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part70 : ∀ j : Fin 8,address ((70*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part71 : ∀ j : Fin 8,address ((71*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part72 : ∀ j : Fin 8,address ((72*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part73 : ∀ j : Fin 8,address ((73*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part74 : ∀ j : Fin 8,address ((74*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part75 : ∀ j : Fin 8,address ((75*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part76 : ∀ j : Fin 8,address ((76*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part77 : ∀ j : Fin 8,address ((77*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part78 : ∀ j : Fin 8,address ((78*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part79 : ∀ j : Fin 8,address ((79*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part80 : ∀ j : Fin 8,address ((80*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part81 : ∀ j : Fin 8,address ((81*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part82 : ∀ j : Fin 8,address ((82*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part83 : ∀ j : Fin 8,address ((83*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part84 : ∀ j : Fin 8,address ((84*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part85 : ∀ j : Fin 8,address ((85*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part86 : ∀ j : Fin 8,address ((86*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part87 : ∀ j : Fin 8,address ((87*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part88 : ∀ j : Fin 8,address ((88*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part89 : ∀ j : Fin 8,address ((89*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part90 : ∀ j : Fin 8,address ((90*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part91 : ∀ j : Fin 8,address ((91*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part92 : ∀ j : Fin 8,address ((92*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part93 : ∀ j : Fin 8,address ((93*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part94 : ∀ j : Fin 8,address ((94*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part95 : ∀ j : Fin 8,address ((95*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part96 : ∀ j : Fin 8,address ((96*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part97 : ∀ j : Fin 8,address ((97*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part98 : ∀ j : Fin 8,address ((98*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part99 : ∀ j : Fin 8,address ((99*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part100 : ∀ j : Fin 8,address ((100*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part101 : ∀ j : Fin 8,address ((101*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part102 : ∀ j : Fin 8,address ((102*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part103 : ∀ j : Fin 8,address ((103*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part104 : ∀ j : Fin 8,address ((104*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part105 : ∀ j : Fin 8,address ((105*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part106 : ∀ j : Fin 8,address ((106*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part107 : ∀ j : Fin 8,address ((107*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part108 : ∀ j : Fin 8,address ((108*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part109 : ∀ j : Fin 8,address ((109*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part110 : ∀ j : Fin 8,address ((110*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part111 : ∀ j : Fin 8,address ((111*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part112 : ∀ j : Fin 8,address ((112*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part113 : ∀ j : Fin 8,address ((113*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part114 : ∀ j : Fin 8,address ((114*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part115 : ∀ j : Fin 8,address ((115*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part116 : ∀ j : Fin 8,address ((116*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part117 : ∀ j : Fin 8,address ((117*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part118 : ∀ j : Fin 8,address ((118*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part119 : ∀ j : Fin 8,address ((119*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part120 : ∀ j : Fin 8,address ((120*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part121 : ∀ j : Fin 8,address ((121*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part122 : ∀ j : Fin 8,address ((122*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part123 : ∀ j : Fin 8,address ((123*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part124 : ∀ j : Fin 8,address ((124*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part125 : ∀ j : Fin 8,address ((125*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part126 : ∀ j : Fin 8,address ((126*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part127 : ∀ j : Fin 8,address ((127*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part128 : ∀ j : Fin 8,address ((128*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part129 : ∀ j : Fin 8,address ((129*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part130 : ∀ j : Fin 8,address ((130*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part131 : ∀ j : Fin 8,address ((131*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part132 : ∀ j : Fin 8,address ((132*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part133 : ∀ j : Fin 8,address ((133*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part134 : ∀ j : Fin 8,address ((134*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part135 : ∀ j : Fin 8,address ((135*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part136 : ∀ j : Fin 8,address ((136*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part137 : ∀ j : Fin 8,address ((137*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part138 : ∀ j : Fin 8,address ((138*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part139 : ∀ j : Fin 8,address ((139*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part140 : ∀ j : Fin 8,address ((140*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part141 : ∀ j : Fin 8,address ((141*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part142 : ∀ j : Fin 8,address ((142*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part143 : ∀ j : Fin 8,address ((143*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part144 : ∀ j : Fin 8,address ((144*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part145 : ∀ j : Fin 8,address ((145*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part146 : ∀ j : Fin 8,address ((146*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part147 : ∀ j : Fin 8,address ((147*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part148 : ∀ j : Fin 8,address ((148*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part149 : ∀ j : Fin 8,address ((149*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part150 : ∀ j : Fin 8,address ((150*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part151 : ∀ j : Fin 8,address ((151*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part152 : ∀ j : Fin 8,address ((152*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part153 : ∀ j : Fin 8,address ((153*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part154 : ∀ j : Fin 8,address ((154*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part155 : ∀ j : Fin 8,address ((155*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part156 : ∀ j : Fin 8,address ((156*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part157 : ∀ j : Fin 8,address ((157*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part158 : ∀ j : Fin 8,address ((158*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part159 : ∀ j : Fin 8,address ((159*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part160 : ∀ j : Fin 8,address ((160*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part161 : ∀ j : Fin 8,address ((161*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part162 : ∀ j : Fin 8,address ((162*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part163 : ∀ j : Fin 8,address ((163*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part164 : ∀ j : Fin 8,address ((164*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part165 : ∀ j : Fin 8,address ((165*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part166 : ∀ j : Fin 8,address ((166*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part167 : ∀ j : Fin 8,address ((167*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part168 : ∀ j : Fin 8,address ((168*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part169 : ∀ j : Fin 8,address ((169*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part170 : ∀ j : Fin 8,address ((170*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part171 : ∀ j : Fin 8,address ((171*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part172 : ∀ j : Fin 8,address ((172*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part173 : ∀ j : Fin 8,address ((173*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part174 : ∀ j : Fin 8,address ((174*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part175 : ∀ j : Fin 8,address ((175*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part176 : ∀ j : Fin 8,address ((176*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part177 : ∀ j : Fin 8,address ((177*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part178 : ∀ j : Fin 8,address ((178*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part179 : ∀ j : Fin 8,address ((179*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part180 : ∀ j : Fin 8,address ((180*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part181 : ∀ j : Fin 8,address ((181*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part182 : ∀ j : Fin 8,address ((182*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part183 : ∀ j : Fin 8,address ((183*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part184 : ∀ j : Fin 8,address ((184*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part185 : ∀ j : Fin 8,address ((185*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part186 : ∀ j : Fin 8,address ((186*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part187 : ∀ j : Fin 8,address ((187*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part188 : ∀ j : Fin 8,address ((188*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part189 : ∀ j : Fin 8,address ((189*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part190 : ∀ j : Fin 8,address ((190*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part191 : ∀ j : Fin 8,address ((191*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part192 : ∀ j : Fin 8,address ((192*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part193 : ∀ j : Fin 8,address ((193*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part194 : ∀ j : Fin 8,address ((194*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part195 : ∀ j : Fin 8,address ((195*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part196 : ∀ j : Fin 8,address ((196*8+j.val)%1573)=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows (r : Fin 1573) : address r.val=true := by
  have h : ∀ b : Fin 197, ∀ j : Fin 8, address ((b.val*8+j.val)%1573)=true := by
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
    · exact part112
    · exact part113
    · exact part114
    · exact part115
    · exact part116
    · exact part117
    · exact part118
    · exact part119
    · exact part120
    · exact part121
    · exact part122
    · exact part123
    · exact part124
    · exact part125
    · exact part126
    · exact part127
    · exact part128
    · exact part129
    · exact part130
    · exact part131
    · exact part132
    · exact part133
    · exact part134
    · exact part135
    · exact part136
    · exact part137
    · exact part138
    · exact part139
    · exact part140
    · exact part141
    · exact part142
    · exact part143
    · exact part144
    · exact part145
    · exact part146
    · exact part147
    · exact part148
    · exact part149
    · exact part150
    · exact part151
    · exact part152
    · exact part153
    · exact part154
    · exact part155
    · exact part156
    · exact part157
    · exact part158
    · exact part159
    · exact part160
    · exact part161
    · exact part162
    · exact part163
    · exact part164
    · exact part165
    · exact part166
    · exact part167
    · exact part168
    · exact part169
    · exact part170
    · exact part171
    · exact part172
    · exact part173
    · exact part174
    · exact part175
    · exact part176
    · exact part177
    · exact part178
    · exact part179
    · exact part180
    · exact part181
    · exact part182
    · exact part183
    · exact part184
    · exact part185
    · exact part186
    · exact part187
    · exact part188
    · exact part189
    · exact part190
    · exact part191
    · exact part192
    · exact part193
    · exact part194
    · exact part195
    · exact part196
  let b : Fin 197 := ⟨r.val/8,by omega⟩
  let j : Fin 8 := ⟨r.val%8,by omega⟩
  have e : (b.val*8+j.val)%1573=r.val := by simp only [b,j];omega
  exact e ▸ h b j
end ResearchVerification.Friedland.SquareH2.SparseCell11

end
section
namespace ResearchVerification.Friedland.SquareH2.SparseCell11
open _root_.Friedland.Word.Multiplication.Sparse

open ResearchVerification.Friedland.SquareH2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowIndex : Row 13 11 ≃ Fin 1573 :=
  ((Equiv.refl (Fin 13)).prodCongr finProdFinEquiv).trans finProdFinEquiv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness : DistinguishedGrid.Witness (A:=Fin 13) (B:=Fin 11) (0 : Fin 71) := by
  refine cell_witness 0 data rowIndex.symm ?_ ?_ ?_
  · simp [Col,MiniCell.CellCol]
  · decide +kernel
  · rintro ⟨i,j,k⟩
    have hp := all_rows (rowIndex (i,j,k))
    have hi : (rowIndex (i,j,k)).val/121=i.val := by
      change (k.val+11*j.val+121*i.val)/121=i.val
      omega
    have hj : (rowIndex (i,j,k)).val/11%11=j.val := by
      change (k.val+11*j.val+121*i.val)/11%11=j.val
      omega
    have hk : (rowIndex (i,j,k)).val%11=k.val := by
      change (k.val+11*j.val+121*i.val)%11=k.val
      omega
    unfold address at hp
    rw [hi,hj,hk] at hp
    exact hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square : SquareWidthAnchors.BoundedSquare 13 781 :=
  DistinguishedGrid.bounded 13 11 71 781 0 (by decide) (by decide) witness
end ResearchVerification.Friedland.SquareH2.SparseCell11

end

open ResearchVerification.Friedland.SquareH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact SparseCell11.square
