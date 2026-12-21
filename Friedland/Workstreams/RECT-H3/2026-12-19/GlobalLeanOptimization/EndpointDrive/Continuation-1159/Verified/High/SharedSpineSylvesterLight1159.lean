import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine
open Polynomial Matrix Module

/-- Coefficient matrix for (u,v) ↦ g*u+f*v. The column convention
keeps the first m columns for u and the final n for v. -/
def lightSylvester1159 {R : Type*} [Semiring R] (f g : R[X]) (m n : ℕ) :
    Matrix (Fin (m+n)) (Fin (m+n)) R :=
  fun i j => j.addCases
    (fun u => if u.val ≤ i.val then g.coeff (i.val-u.val) else 0)
    (fun v => if v.val ≤ i.val then f.coeff (i.val-v.val) else 0)

theorem lightSylvester_map1159 {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    lightSylvester1159 (f.map φ) (g.map φ) m n =
      (lightSylvester1159 f g m n).map φ := by
  ext i j
  induction j using Fin.addCases <;> simp [lightSylvester1159, apply_ite φ]

/-- Short bounded-degree map, in the monomial bases from Polynomial.DegreeLT. -/
private noncomputable def lightSylMap {K : Type*} [Field K] {m n : ℕ}
    (f g : K[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    degreeLT K m × degreeLT K n →ₗ[K] degreeLT K (m+n) where
  toFun pq := ⟨f * pq.2 + g * pq.1, by
    have hu := mem_degreeLT.mp pq.1.property
    have hv := mem_degreeLT.mp pq.2.property
    apply mem_degreeLT.mpr
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rcases eq_or_ne f 0 with rfl | h
      · simp
      exact (degree_mul_le _ _).trans_lt
        (WithBot.add_lt_add_of_le_of_lt (by simpa only [ne_eq, degree_eq_bot] using h)
          (degree_le_of_natDegree_le hf) hv)
    · rcases eq_or_ne g 0 with rfl | h
      · simp
      exact (degree_mul_le _ _).trans_lt
        ((WithBot.add_lt_add_of_le_of_lt (by simpa only [ne_eq, degree_eq_bot] using h)
          (degree_le_of_natDegree_le hg) hu).trans_eq (add_comm _ _))⟩
  map_add' p q := by ext1; dsimp; ring
  map_smul' r p := by ext1; simp [smul_add]

private theorem lightSylMatrix {K : Type*} [Field K] {m n : ℕ}
    (f g : K[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (lightSylMap f g hf hg).toMatrix (degreeLT.basisProd K m n)
      (degreeLT.basis K (m+n)) = lightSylvester1159 f g m n := by
  ext i j
  induction j using Fin.addCases <;>
    simp [LinearMap.toMatrix_apply, lightSylvester1159, lightSylMap, coeff_mul_X_pow']

/-- Recover the small-degree polynomial relation from a singular
coefficient matrix, and conversely. -/
private theorem lightSyl_zero_iff {K : Type*} [Field K] {m n : ℕ}
    (f g : K[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (lightSylvester1159 f g m n).det = 0 ↔
      ∃ p : degreeLT K m × degreeLT K n, p ≠ 0 ∧
        f * (p.2 : K[X]) + g * (p.1 : K[X]) = 0 := by
  classical
  let A := lightSylvester1159 f g m n
  let b := degreeLT.basisProd K m n
  let c := degreeLT.basis K (m+n)
  let F := lightSylMap f g hf hg
  have hm : ∀ p, A.mulVec (b.repr p) = c.repr (F p) := by
    intro p
    have h' : F.toMatrix b c = A := lightSylMatrix f g hf hg
    exact h' ▸ F.toMatrix_mulVec_repr b c p
  constructor
  · intro hd
    obtain ⟨x, hn, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let p := b.equivFun.symm x
    have he : (b.repr p : Fin (m+n) → K) = x := b.equivFun.apply_symm_apply x
    have hF : F p = 0 := by
      apply c.equivFun.injective
      change (c.repr (F p) : Fin (m+n) → K) = (c.repr 0 : Fin (m+n) → K)
      rw [← hm, he, hx, map_zero]
      rfl
    refine ⟨p, fun hp => hn ?_, ?_⟩
    · rw [← he, hp, map_zero]; rfl
    · exact congrArg Subtype.val hF
  · rintro ⟨p,hp,hF⟩
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    have hp' : (fun i => b.repr p i) ≠ 0 := by
      intro hz
      apply hp
      apply b.equivFun.injective
      simp [hz]
    have hF' : F p = 0 := Subtype.ext hF
    exact ⟨fun i => b.repr p i, hp', by rw [hm, hF', map_zero]; rfl⟩

/-- The determinant criterion uses Bézout divisibility and a common
factor; it does not use Resultant.Basic or a splitting-field construction. -/
theorem lightSylvester_det_ne_zero_iff1159 {K : Type*} [Field K]
    (f g : K[X]) (hf : f.Monic) (hg : g ≠ 0) :
    (lightSylvester1159 f g f.natDegree g.natDegree).det ≠ 0 ↔ IsCoprime f g := by
  classical
  rw [ne_eq, lightSyl_zero_iff f g le_rfl le_rfl]
  constructor
  · intro h
    by_contra hc
    let d := EuclideanDomain.gcd f g
    have hd : ¬IsUnit d := fun hu => hc (EuclideanDomain.gcd_isUnit_iff.mp hu)
    obtain ⟨u,hu⟩ := EuclideanDomain.gcd_dvd_left f g
    obtain ⟨v,hv⟩ := EuclideanDomain.gcd_dvd_right f g
    change f = d*u at hu
    change g = d*v at hv
    have hu0 : u ≠ 0 := by intro h0; apply hf.ne_zero; simp [hu,h0]
    have hv0 : v ≠ 0 := by intro h0; apply hg; simp [hv,h0]
    have hd0 : d ≠ 0 := by intro h0; apply hf.ne_zero; simp [hu,h0]
    have hpos : 0 < d.natDegree :=
      natDegree_pos_of_not_isUnit_of_dvd_monic hf hd ⟨u,hu⟩
    have huD : u.natDegree < f.natDegree := by rw [hu,Polynomial.natDegree_mul hd0 hu0]; omega
    have hvD : v.natDegree < g.natDegree := by rw [hv,Polynomial.natDegree_mul hd0 hv0]; omega
    let p : degreeLT K f.natDegree := ⟨u, mem_degreeLT.mpr
      ((degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr huD))⟩
    let q : degreeLT K g.natDegree := ⟨-v, mem_degreeLT.mpr (by
      rw [degree_neg]; exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hvD))⟩
    apply h
    refine ⟨(p,q), ?_, ?_⟩
    · intro hh
      exact hu0 (congrArg (fun z : degreeLT K f.natDegree × degreeLT K g.natDegree =>
        (z.1 : K[X])) hh)
    · change f * (-v) + g*u = 0
      rw [hu,hv]
      ring
  · intro h hc
    obtain ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,hn,he⟩ := hc
    change f*v + g*u = 0 at he
    have hfu : f ∣ g*u := ⟨-v, by
      have hh := eq_neg_of_add_eq_zero_right he
      simpa using hh⟩
    have hdiv : f ∣ u := h.dvd_of_dvd_mul_left hfu
    have h0 : u = 0 := by
      by_contra hne
      have hu' := mem_degreeLT.mp hu
      rw [degree_eq_natDegree hne] at hu'
      exact (not_lt_of_ge (natDegree_le_of_dvd hdiv hne)) (WithBot.coe_lt_coe.mp hu')
    have hv0 : v = 0 := by
      rw [h0,mul_zero,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hf.ne_zero
    exact hn (Prod.ext (Subtype.ext h0) (Subtype.ext hv0))

#print axioms lightSylvester_map1159
#print axioms lightSylvester_det_ne_zero_iff1159
end RectangularH3.SharedSpine
