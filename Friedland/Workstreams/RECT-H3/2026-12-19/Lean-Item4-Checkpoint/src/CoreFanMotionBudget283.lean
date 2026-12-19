import ProjectiveContactRanks110
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The HIGHER movement charge at full or nonfull support. Once the
physical flag derivative has its actual quotient compatibility, the
projection to the Z direction loses at most p(p_Z-p), even when P
and Z share the same actual record. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

variable {K U V X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

omit [FiniteDimensional K V] [FiniteDimensional K X] in
private theorem projected_rank_budget142 (f : U →ₗ[K] V) (g : U →ₗ[K] X) :
    finrank K (LinearMap.range f) ≤ finrank K (LinearMap.range g) +
      finrank K ((LinearMap.ker g).map f) := by
  have h := rank_projected_kernel g f
  have hcomp : (LinearMap.snd K X V).comp (g.prod f)=f := by
    ext x
    rfl
  have hr := congrArg LinearMap.range hcomp
  rw [LinearMap.range_comp] at hr
  have hf := Submodule.finrank_map_le (f:=LinearMap.snd K X V) (p:=LinearMap.range (g.prod f))
  rw [hr,← h,add_comm] at hf
  exact hf

/-- The rank loss is a bound on the same derivative source U, not a
sum of ranks of independently selected tangent curves. -/
theorem higher_flag_motion_quotient_budget142
    (P Z : Submodule K V) (hPZ : P ≤ Z)
    (dP : U →ₗ[K] (P →ₗ[K] V ⧸ P))
    (dZ : U →ₗ[K] (Z →ₗ[K] V ⧸ Z))
    (hCompat : ∀ u p, Submodule.factor hPZ (dP u p) = dZ u ⟨p.val,hPZ p.property⟩) :
    finrank K (LinearMap.range dP) ≤ finrank K (LinearMap.range dZ) +
      finrank K P * (finrank K Z-finrank K P) := by
  let π := Submodule.factor hPZ
  let L : (P →ₗ[K] LinearMap.ker π) →ₗ[K] (P →ₗ[K] (V ⧸ P)) :=
    LinearMap.llcomp K _ _ _ (LinearMap.ker π).subtype
  have hSub : (LinearMap.ker dZ).map dP ≤ LinearMap.range L := by
    rintro φ ⟨u,hu,rfl⟩
    let f : P →ₗ[K] LinearMap.ker π := (dP u).codRestrict _ (by
      intro p
      apply LinearMap.mem_ker.mpr
      rw [show π (dP u p)=dZ u ⟨p.val,hPZ p.property⟩ from hCompat u p]
      rw [LinearMap.mem_ker.mp hu,LinearMap.zero_apply])
    exact ⟨f,rfl⟩
  have hDim := Submodule.finrank_mono hSub
  have hL := LinearMap.finrank_range_le L
  rw [Module.finrank_linearMap] at hL
  have hSurj : Function.Surjective π := by
    intro v
    obtain ⟨u,rfl⟩ := Z.mkQ_surjective v
    exact ⟨P.mkQ u,Submodule.factor_mk hPZ u⟩
  have hF := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top] at hF
  have h₀ := P.finrank_quotient_add_finrank
  have h₁ := Z.finrank_quotient_add_finrank
  have hMono := Submodule.finrank_mono hPZ
  have hEq : finrank K (LinearMap.ker π)=finrank K Z-finrank K P := by omega
  rw [hEq] at hL
  have hBound := projected_rank_budget142 dP dZ
  exact hBound.trans (Nat.add_le_add_left (hDim.trans hL) _)

/-- Exact scalar bridge into HIGHER §1: the previously checked P rank
equality and the coflag identities reduce the charge to the Z rank. -/
theorem higher_actual_motion_charge142
    (ν r w c p pZ dp dz : ℕ)
    (hν : 0<ν) (hpp : p≤pZ) (hsplit : p=c ∨ p=pZ)
    (hP : dp+c*p=ν+r*w)
    (hZ : dp≤dz+p*(pZ-p)) :
    1+r*w≤dz+c*pZ := by
  rcases hsplit with hp|hp
  · subst c
    have hExp : p*pZ = p*(pZ-p)+p*p := by
      nth_rw 1 [← Nat.sub_add_cancel hpp]
      rw [Nat.mul_add]
    omega
  · subst pZ
    rw [Nat.sub_self,mul_zero,add_zero] at hZ
    omega

#print axioms higher_flag_motion_quotient_budget142
#print axioms higher_actual_motion_charge142
end
end RectangularH3.Projective
