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
theorem checked : PackedTransfer.check minor=true := by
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
  · exact PackedTransfer.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) (by decide) checked

theorem square : SquareWidthAnchors.BoundedSquare 13 781 :=
  DistinguishedGrid.bounded 13 11 71 781 0 (by decide) (by decide) witness


end ResearchVerification.Friedland.SquareH2.GridAnchor11

end

end

end

open ResearchVerification.Friedland.SquareH2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact GridAnchor11.square
