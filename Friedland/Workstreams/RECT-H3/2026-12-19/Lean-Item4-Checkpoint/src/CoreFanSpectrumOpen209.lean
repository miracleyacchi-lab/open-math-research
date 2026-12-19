import CoreFanSylvester209
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.Funext

/-! A single polynomial guard on the actual endpoint parameters.
A rank promise at independently sampled endpoints is not used. -/
namespace RectangularH3.FortyEight.SmallWide
open Polynomial Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

noncomputable def higherSpectrumGuard209 {d : ℕ}
    (A : Matrix (Fin (d+1)) (Fin (d+1)) R) : R :=
  (higherSylvester209 d (d+1) A.charpoly A.charpoly.derivative).det

theorem higherSpectrumGuard_map209 {S : Type*} [CommRing S] (f : R →+* S)
    {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) R) :
    f (higherSpectrumGuard209 A) = higherSpectrumGuard209 (A.map f) := by
  unfold higherSpectrumGuard209
  rw [RingHom.map_det]
  change ((higherSylvester209 d (d+1) A.charpoly A.charpoly.derivative).map f).det = _
  rw [higherSylvester_map209,← Polynomial.derivative_map,← Matrix.charpoly_map]

variable {K : Type*} [Field K]

theorem higherGuard_diag_ne209 {d : ℕ} (z : Fin (d+1) → K) (hz : Function.Injective z) :
    higherSpectrumGuard209 (Matrix.diagonal z) ≠ 0 := by
  let p := (Matrix.diagonal z).charpoly
  have hdeg : p.natDegree=d+1 := by simp [p]
  have hp : p.degree=(↑(d+1):WithBot ℕ) := by
    rw [degree_eq_natDegree ((Matrix.charpoly_monic (Matrix.diagonal z)).ne_zero),hdeg]
  have hq : p.derivative.degree≤d :=
    (natDegree_le_iff_degree_le).1 (by simpa only [hdeg,Nat.add_sub_cancel] using natDegree_derivative_le p)
  have hsep : p.Separable := by
    rw [show p=(Matrix.diagonal z).charpoly from rfl, Matrix.charpoly_diagonal]
    exact Polynomial.separable_prod_X_sub_C_iff.2 hz
  exact higherSylvester_det_ne209 hp hq ((Polynomial.separable_def _).1 hsep)

theorem higherGuard_bezout209 {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (hA : higherSpectrumGuard209 A ≠ 0) :
    ∃ u v : Polynomial K, u*A.charpoly+v*A.charpoly.derivative=1 := by
  have hp : A.charpoly.natDegree=d+1 := by simp
  have h₁ : A.charpoly.degree≤d+1 := natDegree_le_iff_degree_le.1 hp.le
  have h₂ : A.charpoly.derivative.degree≤d := natDegree_le_iff_degree_le.1
    (by simpa only [hp,Nat.add_sub_cancel] using natDegree_derivative_le A.charpoly)
  exact higherSylvester_bezout209 (m:=d) (n:=d+1) h₁ h₂ (by omega) hA

theorem higherCommonSpectrum209 {σ J : Type*} [Fintype J] [Infinite K] {d : ℕ}
    (changes : J → Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial σ K))
    (localDiagonal : ∀ j, ∃ (pt : σ → K) (z : Fin (d+1) → K),
      Function.Injective z ∧ (changes j).map (MvPolynomial.eval pt) = Matrix.diagonal z)
    (Q : MvPolynomial σ K) (hQ : Q ≠ 0) :
    ∃ pt : σ → K, MvPolynomial.eval pt Q ≠ 0 ∧
      ∀ j, let p := ((changes j).map (MvPolynomial.eval pt)).charpoly
           ∃ u v : Polynomial K, u*p+v*p.derivative=1 := by
  classical
  let G (j : J) := higherSpectrumGuard209 (changes j)
  have hG (j : J) : G j ≠ 0 := by
    obtain ⟨pt,z,hz,he⟩ := localDiagonal j
    intro h
    have hz' := higherGuard_diag_ne209 z hz
    apply hz'
    rw [← he,← higherSpectrumGuard_map209]
    exact congrArg (MvPolynomial.eval pt) h |>.trans (map_zero _)
  have hprod : Q*(∏ j, G j) ≠ 0 :=
    mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr (fun j _ => hG j))
  obtain ⟨pt,hpt⟩ : ∃ pt : σ → K, MvPolynomial.eval pt (Q*(∏ j, G j)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (MvPolynomial.funext fun pt => (h pt).trans (map_zero _).symm)
  rw [map_mul,map_prod] at hpt
  refine ⟨pt,left_ne_zero_of_mul hpt,fun j => ?_⟩
  have hj := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hpt)) j (Finset.mem_univ _)
  apply higherGuard_bezout209
  rwa [← higherSpectrumGuard_map209]

#print axioms higherCommonSpectrum209
end RectangularH3.FortyEight.SmallWide
