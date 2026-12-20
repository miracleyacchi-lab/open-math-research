import SixOneLiteralIntegratedM
import SixOneEpsLift145
import SixOneLiteralSubbank
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {L K : A → Type*} [∀ g, Fintype (L g)] {J : Type*} [Fintype J]

theorem actualOwnThirdGenerator
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (B₀ B₁ : Matrix (ownerIndex A C K) J ℂ)
    (l : Sigma L) (hQ : Function.Surjective (Q l.1)) (v : K l.1 → ℂ) :
    ∃ w, (epsActual (actualSixOneO Q y z) B₀ B₁ 0).mulVec w =
      fun r => if h : r.1 = l.1 then v (cast (congrArg K h) r.2.1) * z l r.2.2 else 0 := by
  classical
  obtain ⟨x,rfl⟩ := hQ v
  let u : (Sigma L × B) → ℂ := fun q => if q.1 = l then x q.2 else 0
  refine ⟨Sum.elim (Sum.elim 0 u) 0,?_⟩
  rw [epsActual, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
  let A₀ : Matrix (ownerIndex A C K) (Sigma L × A) ℂ :=
    fun r c => if r.1=c.2 then Q r.1 (y c.1) r.2.1 * z c.1 r.2.2 else 0
  let O₀ : Matrix (ownerIndex A C K) (Sigma L × B) ℂ :=
    fun r c => ownRadialBase c.1 r.1 * Q r.1 (fun b => if b=c.2 then 1 else 0) r.2.1 * z c.1 r.2.2
  have he : (Matrix.fromCols A₀ O₀).mulVec (Sum.elim 0 u) = O₀.mulVec u := by
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,zero_add]
  change (Matrix.fromCols A₀ O₀).mulVec (Sum.elim 0 u) = _
  rw [he]
  change (fun r : Sigma (fun g : A => K g × C) => ∑ c : Sigma L × B,
    (ownRadialBase c.1 r.1 * Q r.1 (fun b => if b=c.2 then 1 else 0) r.2.1 *
      z c.1 r.2.2) * u c) = _
  funext r
  simp only [u,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [if_true]
    by_cases h : r.1 = l.1
    · rcases l with ⟨g,l⟩
      rcases r with ⟨g',k,c⟩
      change g'=g at h
      subst g'
      simp only [ownRadialBase,if_true,one_mul,dif_pos,cast_eq]
      have hx : (∑ b, x b • (fun b' : B => if b'=b then 1 else 0)) = x := by
        funext b
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · simp
      have he : (∑ b, x b • Q g (fun b' : B => if b'=b then 1 else 0)) = Q g x := by
        simp only [← map_smul,← map_sum,hx]
      rw [← he, Finset.sum_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    · simp [ownRadialBase,h]
  · intro l' _ hl'
    simp [hl']
  · simp
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualOwnThirdGenerator
