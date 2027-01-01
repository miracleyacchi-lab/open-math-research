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

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact PureSlices.pure11
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact PureSlices.pure13
