import ElevenNonself13Raw
import ModularLift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.ElevenCore
open Matrix
noncomputable section

abbrev E13Rows := (Fin 2 × Fin 8) ⊕ ((Fin 5 × Fin 5) ⊕ (Fin 5 ⊕ Fin 6))
abbrev E13Cols := Fin 5 × Fin 8

def e13SrcInt (j : Fin 5) (u : Fin 8) : ℤ :=
  (e13SeedState 1 (9*j.val+u.val+1)%1009:ℕ)
def e13SrcYInt (j : Fin 5) : ℤ :=
  (e13SeedState 1 (9*(j.val+1))%1009:ℕ)
def e13DstInt (j : Fin 5) (u : Fin 8) : ℤ :=
  (e13SeedState 2001 (9*j.val+u.val+1)%1009:ℕ) *
  (e13SeedState 2001 (9*(j.val+1))%1009:ℕ)

/-- All 52 original equations in the 40 pullback coordinates. The
coefficient product is taken in ℤ on the original integer representatives,
so characteristic-zero and modular ranks refer to the same matrix. -/
def e13ActualInteger : Matrix E13Rows E13Cols ℤ := fun row c =>
  match row with
  | .inl (i,u) =>
      if c.2=u then e13SrcInt c.1 ⟨6+i.val,by have := i.isLt; omega⟩*e13SrcYInt c.1 else 0
  | .inr (.inl (j,i)) => if c.1=j then e13DstInt i c.2 else 0
  | .inr (.inr (.inl j)) => if c.1=j then e13SrcInt j c.2 else 0
  | .inr (.inr (.inr i)) =>
    let u : Fin 8 := Fin.castLE (by decide) i
    if c.2=u then e13SrcInt c.1 u*e13SrcYInt c.1 else 0

private def e13ActualMod : Matrix E13Rows E13Cols (ZMod 1009) :=
  e13ActualInteger.map (Int.castRingHom (ZMod 1009))

private theorem e13x_map (j : Fin 5) (u : Fin 8) : (e13SrcInt j u:ZMod 1009)=e13X j u := by
  rw [e13_seed_x]
  simp only [e13SrcInt,Int.cast_natCast]
private theorem e13y_map (j : Fin 5) : (e13SrcYInt j:ZMod 1009)=e13Y j := by
  rw [e13_seed_y]
  simp only [e13SrcYInt,Int.cast_natCast]
private theorem e13d_map (j : Fin 5) (u : Fin 8) : (e13DstInt j u:ZMod 1009)=e13D j u := by
  rw [e13_seed_d]
  simp only [e13DstInt,Int.cast_mul,Int.cast_natCast]

theorem e13_actual_mod_zero (v : E13Cols → ZMod 1009)
    (hv : e13ActualMod.mulVec v=0) : v=0 := by
  let Z : Matrix (Fin 5) (Fin 8) (ZMod 1009) := fun j u => v (j,u)
  have hL : e13L * Z=0 := by
    apply Matrix.ext
    intro i u
    change (∑ j, e13L i j * v (j,u))=0
    simp_rw [e13_actual_lower]
    have h := congrFun hv (.inl (i,u))
    simpa [e13ActualMod,e13ActualInteger,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,e13x_map,e13y_map] using h
  have hD : e13D * Z.transpose=0 := by
    apply Matrix.ext
    intro i j
    change (∑ u, e13D i u * v (j,u))=0
    have h := congrFun hv (.inr (.inl (j,i)))
    simpa [e13ActualMod,e13ActualInteger,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,e13d_map] using h
  have hS (j : Fin 5) : (∑ u : Fin 8,e13X j u*Z j u)=0 := by
    have h := congrFun hv (.inr (.inr (.inl j)))
    simpa [e13ActualMod,e13ActualInteger,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,e13x_map,Z] using h
  have hU (i : Fin 6) :
      (∑ j : Fin 5,e13X j (Fin.castLE (by decide) i)*e13Y j*
        Z j (Fin.castLE (by decide) i))=0 := by
    have h := congrFun hv (.inr (.inr (.inr i)))
    simpa [e13ActualMod,e13ActualInteger,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      ite_mul,e13x_map,e13y_map,Z] using h
  have hZ := eleven_nonself_1_3_raw_zero Z hL hD hS hU
  funext p
  exact congrFun (congrFun hZ p.1) p.2

theorem eleven_nonself_1_3_actual_complex :
    Function.Injective (e13ActualInteger.map (Int.castRingHom ℂ)).mulVec := by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have hmod : Function.Injective (Matrix.toLin' e13ActualMod) := by
    intro u v huv
    have h : e13ActualMod.mulVec (u-v)=0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr huv
    exact sub_eq_zero.mp (e13_actual_mod_zero _ h)
  obtain ⟨F,hF⟩ := (Matrix.toLin' e13ActualMod).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hmod)
  have hM : F.toMatrix' * e13ActualMod=1 := by
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hF
  have hT : (e13ActualInteger.transpose.map (Int.castRingHom (ZMod 1009))) *
      (F.toMatrix').transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one,Matrix.transpose_map,e13ActualMod]
      using congrArg Matrix.transpose hM
  have hs := RectangularH3.int_matrix_surjective_of_mod_rightInverse (F:=ℂ)
    e13ActualInteger.transpose (F.toMatrix').transpose hT
  rw [Matrix.transpose_map] at hs
  obtain ⟨R,hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hLeft : R.transpose * (e13ActualInteger.map (Int.castRingHom ℂ))=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
      using congrArg Matrix.transpose hR
  intro u v h
  have h' := congrArg R.transpose.mulVec h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hLeft,Matrix.one_mulVec,Matrix.one_mulVec] at h'

#print axioms eleven_nonself_1_3_actual_complex
end
end RectangularH3.ElevenCore
