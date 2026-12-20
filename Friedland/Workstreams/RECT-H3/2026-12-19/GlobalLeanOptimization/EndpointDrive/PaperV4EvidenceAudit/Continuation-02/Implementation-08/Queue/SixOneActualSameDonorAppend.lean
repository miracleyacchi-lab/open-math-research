import SixOneActualLimitPhysical
import SixOneActualOrdinary143
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section

theorem actualSameDonorProjectionAppend
    {A B C T : Type*} [DecidableEq A] [DecidableEq B] {L K : A → Type*}
    [DecidableEq (Sigma L)] [∀ g,DecidableEq (L g)] [∀ g,Fintype (K g)] [Fintype T]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (Y : (i : A) → Module.Basis (L i) ℂ (LinearMap.ker (Q i)))
    (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (g i : A) (j : L i)
    (third : ((C → ℂ) ⧸ SixOneThirdRemoved.removed R z g) ≃ₗ[ℂ] (T → ℂ))
    (W : Submodule ℂ (K g × T → ℂ)) (hW : W ≠ ⊤) :
    ∃ (P : (B → ℂ) →ₗ[ℂ] (K g → ℂ)) (v : C → ℂ),
      (∀ k, k ≠ j → P (Y i k).val = Q g (Y i k).val) ∧
      let Q' : (g' : A) → (B → ℂ) →ₗ[ℂ] (K g' → ℂ) := Function.update Q g P
      let z' := Function.update z ⟨i,j⟩ v
      let y : Sigma L → B → ℂ := fun l => (Y l.1 l.2).val
      (∀ g', g' ≠ g → Q' g' = Q g') ∧
      (fun p : K g × T =>
        third ((SixOneThirdRemoved.removed R z g).mkQ (fun c =>
          (actualSixOneO Q' y z').col (Sum.inl (⟨i,j⟩,g)) ⟨g,(p.1,c)⟩)) p.2) ∉ W := by
  obtain ⟨u,t,hu⟩ := sixActualOrdinaryOutside143 W hW
  let q := third.toLinearMap.comp (SixOneThirdRemoved.removed R z g).mkQ
  have hq : Function.Surjective q := third.surjective.comp (SixOneThirdRemoved.removed R z g).mkQ_surjective
  obtain ⟨v,hv⟩ := hq t
  let f : LinearMap.ker (Q i) →ₗ[ℂ] (K g → ℂ) :=
    (Y i).constr ℂ (Function.update (fun k => Q g (Y i k).val) j u)
  obtain ⟨P,hP⟩ := f.exists_extend
  have hval (k : L i) : P (Y i k).val = Function.update (fun h => Q g (Y i h).val) j u k := by
    have he := LinearMap.congr_fun hP (Y i k)
    change P (Y i k).val = f (Y i k) at he
    rw [he,Module.Basis.constr_basis]
  refine ⟨P,v,fun k hk => (hval k).trans (Function.update_of_ne hk _ _),?_,?_⟩
  · intro g' hg'
    exact Function.update_of_ne hg' _ _
  · suffices he : (fun p : K g × T =>
        third ((SixOneThirdRemoved.removed R z g).mkQ (fun c =>
          (actualSixOneO (Function.update Q g P) (fun l => (Y l.1 l.2).val)
            (Function.update z ⟨i,j⟩ v)).col (Sum.inl (⟨i,j⟩,g)) ⟨g,(p.1,c)⟩)) p.2) =
      (fun p : K g × T => u p.1 * t p.2) by simpa only [he] using hu
    funext p
    have hcol : (fun c : C => (actualSixOneO (Function.update Q g P)
      (fun l => (Y l.1 l.2).val) (Function.update z ⟨i,j⟩ v)).col (Sum.inl (⟨i,j⟩,g))
      ⟨g,(p.1,c)⟩) = u p.1 • v := by
      funext c
      change (if g=g then Function.update Q g P g (Y i j).val p.1 *
        Function.update z ⟨i,j⟩ v ⟨i,j⟩ c else 0) = _
      simp [hval j]
    rw [hcol,map_smul,map_smul,Pi.smul_apply,smul_eq_mul]
    exact congrArg (fun q => u p.1 * q p.2) hv
end
end RectangularH3.FirstAxes.SixOne
