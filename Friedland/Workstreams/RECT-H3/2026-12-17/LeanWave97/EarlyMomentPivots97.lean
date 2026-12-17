import CenteredProjectionMatrix78
import PacketQuotient
import Mathlib.LinearAlgebra.Vandermonde

/-! Literal moment rows provide one simultaneous pivot witness for every
injective original label list, at every owner and incoming block. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge
open scoped BigOperators

def momentFactors97 {r d : ℕ} (x : Fin r → ℂ) : Fin r → Fin d → ℂ :=
  fun i j => x i ^ j.val

theorem moment_rows_onto97 {r d m : ℕ} (x : Fin r → ℂ) (hx : Function.Injective x)
    (labels : Fin m ↪ Fin r) (h : m ≤ d) :
    Function.Surjective ((labelRows (momentFactors97 (d:=d) x) labels).mulVec) := by
  classical
  let Z := labelRows (momentFactors97 (d:=d) x) labels
  let c := Fin.castLEEmb h
  let V := Matrix.vandermonde (x ∘ labels)
  have hv : Function.Surjective V.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V).mpr
      (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp labels.injective))))
  intro target
  obtain ⟨a,ha⟩ := hv target
  let u : Fin d → ℂ := fun j => ∑ k : Fin m, if c k = j then a k else 0
  refine ⟨u,funext (fun i => ?_)⟩
  rw [←ha]
  change (Z *ᵥ u) i = (V *ᵥ a) i
  simp only [Matrix.mulVec,dotProduct,u,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [mul_ite,Z,V,c,labelRows,momentFactors97]

theorem moment_rows_right_onto97 {r d m : ℕ} (x : Fin r → ℂ) (hx : Function.Injective x)
    (labels : Fin m ↪ Fin r) (h : d ≤ m) :
    Function.Surjective
      (fun w : Fin m → ℂ => Matrix.vecMul w (labelRows (momentFactors97 (d:=d) x) labels)) := by
  classical
  let Z := labelRows (momentFactors97 (d:=d) x) labels
  let c := Fin.castLEEmb h
  let V := Matrix.vandermonde (x ∘ labels ∘ c)
  have hv : Function.Surjective (fun w => Matrix.vecMul w V) :=
    Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V).mpr
      (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr
        (hx.comp (labels.injective.comp c.injective)))))
  intro target
  obtain ⟨a,ha⟩ := hv target
  let u : Fin m → ℂ := fun j => ∑ k : Fin d, if c k = j then a k else 0
  refine ⟨u,funext (fun i => ?_)⟩
  rw [←ha]
  change (Matrix.vecMul u Z) i = (Matrix.vecMul a V) i
  simp only [Matrix.vecMul,dotProduct,u,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [ite_mul,Z,V,c,labelRows,momentFactors97]

theorem moment_quotient_split97 {r d m : ℕ} (x : Fin r → ℂ) (hx : Function.Injective x)
    (labels : Fin m ↪ Fin r) (h : m ≤ d) :
    ∃ F : Matrix (Fin d) (Fin (d-m)) ℂ,
      Packet.QuotientSplit (labelRows (momentFactors97 x) labels) F :=
  Packet.quotient_split _ (moment_rows_onto97 x hx labels h)

#print axioms moment_rows_onto97
#print axioms moment_rows_right_onto97
#print axioms moment_quotient_split97
end RectangularH3.EarlyTransport46
