import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-! Given the actual primary owner U and target projection P, lift the
secondary label space into the actual middle ambient space, with its
full-target intersection EXACTLY the prescribed marked coefficient plane.
This is not a claim that the cross/eigenslot minors are nonzero. -/
namespace RectangularH3.SmallWide.Deficient152

open LinearMap Submodule Module
noncomputable section

theorem ambient_secondary_owner
    {F L W B V : Type*} [Field F]
    [AddCommGroup L] [Module F L] [AddCommGroup W] [Module F W]
    [AddCommGroup B] [Module F B] [AddCommGroup V] [Module F V]
    [FiniteDimensional F L] [FiniteDimensional F B]
    (U : Submodule F B) (P : B →ₗ[F] V) (Y : L →ₗ[F] V)
    (J : W →ₗ[F] L) (φ : W →ₗ[F] U)
    (hPU : Function.Surjective (P.comp U.subtype))
    (hYJ : Function.Injective (Y.comp J))
    (hφ : (P.comp U.subtype).comp φ = Y.comp J)
    (hd : finrank F (L ⧸ range J) = finrank F (B ⧸ U)) :
    ∃ Ψ : L →ₗ[F] B, Function.Injective Ψ ∧
      P.comp Ψ = Y ∧ Ψ.comp J = U.subtype.comp φ ∧
      ker (U.mkQ.comp Ψ) = range J := by
  have hJ : Function.Injective J := fun x y he => hYJ (by rw [comp_apply,comp_apply,he])
  let e : (L ⧸ range J) ≃ₗ[F] (B ⧸ U) := LinearEquiv.ofFinrankEq _ _ hd
  let Z : L →ₗ[F] (B ⧸ U) := e.toLinearMap.comp (range J).mkQ
  have hz (x : L) : Z x=0 ↔ x∈range J := by
    change e ((range J).mkQ x)=0 ↔ x∈range J
    rw [show e ((range J).mkQ x)=0 ↔ (range J).mkQ x=0 by
      simpa only [map_zero] using (e.injective.eq_iff (a := (range J).mkQ x) (b := 0))]
    rw [← LinearMap.mem_ker,ker_mkQ]
  let S : B →ₗ[F] V × (B ⧸ U) := P.prod U.mkQ
  have hs : Function.Surjective S := by
    rintro ⟨v,z⟩
    obtain ⟨x,hx⟩ := U.mkQ_surjective z
    obtain ⟨u,hu⟩ := hPU (v-P x)
    refine ⟨x+(u:B),Prod.ext ?_ ?_⟩
    · change P (x+(u:B))=v
      rw [map_add]
      change P (u:B)=v-P x at hu
      rw [hu]
      abel
    · change U.mkQ (x+(u:B))=z
      rw [map_add,hx,show U.mkQ (u : B)=0 by rw [← LinearMap.mem_ker,ker_mkQ]; exact u.property,add_zero]
  obtain ⟨s,hs'⟩ := S.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  obtain ⟨r,hr⟩ := J.exists_leftInverse_of_injective (ker_eq_bot.mpr hJ)
  let A := Y.prod Z
  let Ψ₀ := s.comp A
  have h0 (x : L) : S (Ψ₀ x)=A x := by
    simpa only [Ψ₀,comp_apply,id_apply] using DFunLike.congr_fun hs' (A x)
  let d := U.subtype.comp φ-Ψ₀.comp J
  have hD (w : W) : S (d w)=0 := by
    change S ((φ w:B)-Ψ₀ (J w))=0
    rw [map_sub,h0]
    apply sub_eq_zero.mpr
    apply Prod.ext
    · change P (φ w:B)=Y (J w)
      exact DFunLike.congr_fun hφ w
    · change U.mkQ (φ w:B)=Z (J w)
      rw [show U.mkQ (φ w : B)=0 by rw [← LinearMap.mem_ker,ker_mkQ]; exact (φ w).property,(hz _).mpr ⟨w,rfl⟩]
  let Ψ := Ψ₀ + d.comp r
  have hS (x : L) : S (Ψ x)=A x := by
    change S (Ψ₀ x+d (r x))=A x
    rw [map_add,h0,hD,add_zero]
  have hP (x : L) : P (Ψ x)=Y x := congrArg Prod.fst (hS x)
  have hQ (x : L) : U.mkQ (Ψ x)=Z x := congrArg Prod.snd (hS x)
  have hM (w : W) : Ψ (J w)=(φ w:B) := by
    have hrw : r (J w)=w := DFunLike.congr_fun hr w
    change Ψ₀ (J w)+d (r (J w))=(φ w:B)
    rw [hrw]
    change Ψ₀ (J w)+((φ w:B)-Ψ₀ (J w))=(φ w:B)
    abel
  have hKer : ker (U.mkQ.comp Ψ)=range J := by
    ext x
    change U.mkQ (Ψ x)=0 ↔ x∈range J
    rw [hQ,hz]
  have hI : Function.Injective Ψ := by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have h0 := LinearMap.mem_ker.mp hx
    have hYr : Y x=0 := by rw [← hP x,h0,map_zero]
    have hZr : Z x=0 := by rw [← hQ x,h0,map_zero]
    obtain ⟨w,hw⟩ := (hz x).mp hZr
    have hw0 : w=0 := hYJ (by simp only [comp_apply,hw,hYr,map_zero])
    rw [←hw,hw0,map_zero]
    exact Submodule.zero_mem _
  exact ⟨Ψ,hI,LinearMap.ext hP,LinearMap.ext hM,hKer⟩

#print axioms ambient_secondary_owner
end
end RectangularH3.SmallWide.Deficient152
