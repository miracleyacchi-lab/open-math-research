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

namespace Friedland.Word.Multiplication.Solver
/-- Generate candidate inverses. Only the subsequent product test is trusted. -/
def lane (x i : ℕ) := (x >>> (48*i)) % 1024
def mask (k : ℕ) := 1023 * (((1 <<< (48*k))-1)/((1 <<< 48)-1))
def reduce (m x : ℕ) := x - 1009 * (((2128329*x) >>> 31) &&& m)
def inv (a : ℕ) := a^1007%1009

theorem reciprocal (u : ℕ) (hu : u ≤ 1008+1008*1008) :
    2128329*u/2^31=u/1009 := by
  change 2128329*u/2147483648=u/1009
  omega

def clear (m p j y : ℕ) := reduce m (y + ((1009-lane y j)%1009)*p)

def eliminate (m : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_,done => done.reverse
  | f+1,j,todo,done =>
    match todo.find? (fun x => lane x j != 0) with
    | none => []
    | some x =>
      let p := reduce m (inv (lane x j) * x)
      let F := clear m p j
      eliminate m f (j+1) ((todo.erase x).map F) (p::done.map F)

def candidate (n : ℕ) (rows : List ℕ) : Array ℕ :=
  ((eliminate (mask (n+n)) n 0
      (rows.zipWith (fun x j => x + (1 <<< (48*(n+j)))) (List.range n)) []).map
      (fun v => v >>> (48*n))).toArray

def vector : (n : ℕ) → (Fin n → F) → ℕ
  | 0,_ => 0
  | n+1,v => (v 0).val + (vector n (fun i => v i.succ) <<< 48)

def solve {n : ℕ} (A : M n) : M n :=
  let xs := candidate n (List.ofFn (fun i => vector n (A i)))
  fun i j => (lane (xs[i.val]?.getD 0) j.val : F)

def confirm {n : ℕ} (A : M n) := test A (solve A) 1

theorem checked {n : ℕ} (A : M n) (hn : n ≤ 2048) (h : confirm A=true) :
    A*solve A=1 := sound _ _ _ hn h

def trial : M 3 := fun i j => (((#[0,3,8,1,2,988,4,7,28]:Array ℕ)[i.val*3+j.val]?.getD 0 : ℕ) : F)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem trial_ok : confirm trial=true := by decide +kernel

end Friedland.Word.Multiplication.Solver

end

section
namespace ResearchVerification.Friedland.SquareH2.PackedTransfer
open Matrix
open _root_.Friedland.Word.Multiplication

def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  Solver.confirm (A.map (Int.castRingHom (ZMod 1009)))

theorem unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hn : n≤2048)
    (h : check A=true) : IsUnit (A.map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  have hm := Solver.checked (A.map (Int.castRingHom (ZMod 1009))) hn h
  have hdet : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 :=
    det_ne_zero_of_right_inverse hm
  have hA : A.det ≠ 0 := by
    intro he
    apply hdet
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change (A.det : ℂ) ≠ 0
  exact_mod_cast hA

theorem surjective {Q D : Type} [Fintype D] [DecidableEq D]
    {n : ℕ} (M : Matrix Q D ℂ) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ Q) (c : Fin n → D)
    (he : ∀ i j,M (e i) (c j)=(A i j:ℂ))
    (hn : n≤2048) (h : check A=true) : Function.Surjective M.mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (unit A hn h)
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin n,if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp_rw [he]
  exact congrFun hv i
end ResearchVerification.Friedland.SquareH2.PackedTransfer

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
theorem checked : PackedTransfer.check minor=true := by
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
  · exact PackedTransfer.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) (by decide) checked

theorem square : SquareWidthAnchors.BoundedSquare 9 217 :=
  DistinguishedGrid.bounded 9 7 31 217 0 (by decide) (by decide) witness


end ResearchVerification.Friedland.SquareH2.GridAnchor7

end

end

end

open ResearchVerification.Friedland.SquareH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact GridAnchor7.square
