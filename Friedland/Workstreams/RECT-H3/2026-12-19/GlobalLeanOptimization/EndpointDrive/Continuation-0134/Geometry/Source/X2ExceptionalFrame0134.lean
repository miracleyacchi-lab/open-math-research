import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! V24 §8.51, lifting the exceptional donor into the original receiver's
ambient second-axis space. The old donor i and the quotient map P_g
are fixed. The new j-frame induces exactly Y, and its intersection
with the old donor is exactly the prescribed lift of W. -/
namespace RectangularH3.X2

open LinearMap
variable {k E V B : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [AddCommGroup B] [Module k B] [FiniteDimensional k E] [FiniteDimensional k B]

theorem exceptional_donor_frame_0134
    (U : Submodule k B) (P : B →ₗ[k] V) (Y : E →ₗ[k] V)
    (W S : Submodule k E) (lift : W →ₗ[k] U)
    (hP : Function.Surjective (P.comp U.subtype))
    (hLift : (P.comp U.subtype).comp lift = Y.comp W.subtype)
    (hInj : Function.Injective (Y.comp W.subtype))
    (hDim : Module.finrank k (E ⧸ W) = Module.finrank k (B ⧸ U))
    (hS : S ≤ LinearMap.ker Y) :
    ∃ J : E →ₗ[k] B, Function.Injective J ∧
      P.comp J = Y ∧ J.comp W.subtype = U.subtype.comp lift ∧
      U ⊓ LinearMap.range J = W.map J ∧ S.map J ≤ LinearMap.ker P := by
  classical
  let e : (E ⧸ W) ≃ₗ[k] (B ⧸ U) := LinearEquiv.ofFinrankEq _ _ hDim
  let A := P.comp U.subtype
  obtain ⟨l, hl⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  obtain ⟨r, hr⟩ := U.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let D : W →ₗ[k] U := lift - l.comp (Y.comp W.subtype)
  have hD (x : W) : A (D x) = 0 := by
    have he := LinearMap.congr_fun hl (Y x)
    have hf := LinearMap.congr_fun hLift x
    change A (lift x) = Y x at hf
    change A (l (Y x)) = Y x at he
    simp [D, hf, he]
  let Dk : W →ₗ[k] LinearMap.ker A := D.codRestrict _ hD
  obtain ⟨Dext,hDext⟩ := Dk.exists_extend
  let Q : E →ₗ[k] (B ⧸ U) := e.toLinearMap.comp W.mkQ
  let L : E →ₗ[k] U := l.comp Y - l.comp (P.comp (r.comp Q))
    + (LinearMap.ker A).subtype.comp Dext
  let J := U.subtype.comp L + r.comp Q
  have hL (x : E) : A (L x) = Y x - P (r (Q x)) := by
    have hle (v : V) : A (l v) = v := LinearMap.congr_fun hl v
    have hzero : A ↑(Dext x) = 0 := (Dext x).2
    simp [L, hle, hzero]
  have hp (x : E) : P (J x) = Y x := by
    change P ((L x : B) + r (Q x)) = Y x
    rw [map_add]
    change A (L x) + P (r (Q x)) = Y x
    rw [hL, sub_add_cancel]
  have hq (x : E) : U.mkQ (J x) = e (W.mkQ x) := by
    have hz : U.mkQ (L x : B) = 0 := by simp
    have hrr : U.mkQ (r (Q x)) = Q x := LinearMap.congr_fun hr (Q x)
    change U.mkQ ((L x : B) + r (Q x)) = Q x
    rw [map_add,hz,hrr,zero_add]
  have hmem (x : E) : J x ∈ U ↔ x ∈ W := by
    rw [← U.ker_mkQ, ← W.ker_mkQ]
    change U.mkQ (J x) = 0 ↔ W.mkQ x = 0
    rw [hq, e.map_eq_zero_iff]
  refine ⟨J, LinearMap.ker_eq_bot.mp ?_, LinearMap.ext hp, ?_, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : J x = 0 := hx
    have hxw : x ∈ W := (hmem x).mp (by simp [hx0])
    have hy0 : Y x = 0 := by rw [← hp, hx0, map_zero]
    have ht : (⟨x,hxw⟩ : W) = 0 := hInj (by simpa using hy0)
    exact congrArg Subtype.val ht
  · ext x
    have hx : Q x = 0 := by simp [Q]
    have hd : Dext x = Dk x := LinearMap.congr_fun hDext x
    change (L x : B) + r (Q x) = lift x
    rw [hx, map_zero, add_zero]
    apply congrArg Subtype.val
    change l (Y x) - l (P (r (Q x))) + (Dext x : U) = lift x
    rw [hx, map_zero, map_zero, map_zero, sub_zero, hd]
    change l (Y x) + (lift x - l (Y x)) = lift x
    exact add_sub_cancel _ _
  · ext z
    constructor
    · rintro ⟨hz,⟨x,rfl⟩⟩
      exact ⟨x,(hmem x).mp hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(hmem x).mpr hx,⟨x,rfl⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hp x).trans (hS hx)
#print axioms exceptional_donor_frame_0134
end RectangularH3.X2
