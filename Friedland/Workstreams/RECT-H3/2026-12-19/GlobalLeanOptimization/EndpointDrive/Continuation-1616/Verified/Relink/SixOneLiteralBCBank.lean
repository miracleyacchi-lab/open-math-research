import SixOneLiteralOwner
import SixOneGenuineArms142
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

namespace SixOneLiteralOwner
theorem flatOwnerQ_simple {A B C : Type*} {K : A → Type*}
    (P : (i : A) → (B → ℂ) →ₗ[ℂ] (K i → ℂ))
    (x : A → ℂ) (y : B → ℂ) (z : C → ℂ)
    (p : ownerIndex A C K) :
    flatOwnerQ P (fun q => x q.1 * y q.2.1 * z q.2.2) p =
      x p.1 * P p.1 y p.2.1 * z p.2.2 := by
  have hy : (fun b => x p.1 * y b * z p.2.2) = (x p.1 * z p.2.2) • y := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  change P p.1 (fun b => x p.1 * y b * z p.2.2) p.2.1 = _
  rw [hy, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem rawBC_pair_projected {A B C : Type*} {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : A → ℂ) (y : B → ℂ) (z : C → ℂ) (s ε : ℂ)
    (r : ownerIndex A C K) :
    flatOwnerQ P (s⁻¹ • (fun q : A×B×C =>
      (V₀ q.1 + ε * V₁ q.1) * y q.2.1 * z q.2.2)) r =
    ((s⁻¹ * V₀ r.1) * P r.1 y r.2.1 * z r.2.2) +
      ε * ((s⁻¹ * V₁ r.1) * P r.1 y r.2.1 * z r.2.2) := by
  rw [map_smul]
  change s⁻¹ * flatOwnerQ P (fun q : A×B×C =>
    (V₀ q.1 + ε * V₁ q.1) * y q.2.1 * z q.2.2) r = _
  rw [flatOwnerQ_simple P (fun g => V₀ g + ε * V₁ g) y z r]
  ring
end SixOneLiteralOwner

namespace RectangularH3.FirstAxes.SixOne
open Polynomial Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C L D : Type*} {J : D → Type*}

def actualAffineV (V₀ V₁ : L → A → ℂ) (ε : ℂ) (l : L) : A → ℂ :=
  V₀ l + ε • V₁ l

def literalBCBank (V₀ V₁ : L → A → ℂ)
    (owner : D → L) (nb : (d : D) → J d → L)
    (s : (d : D) → J d → ℂ) (y : L → B → ℂ) (z : L → C → ℂ) (ε : ℂ) :
    Matrix (A × B × C) (Sigma J) ℂ[X] :=
  fun p c => Polynomial.C ((s c.1 c.2)⁻¹ *
    simpleTensor (actualAffineV V₀ V₁ ε (nb c.1 c.2) -
      actualAffineV V₀ V₁ ε (owner c.1)) (y (nb c.1 c.2)) (z (owner c.1)) p)

theorem literalBCBank_mem (base V₀ V₁ : L → A → ℂ)
    (owner : D → L) (nb : (d : D) → J d → L)
    (hb : ∀ d j, base (nb d j) = base (owner d))
    (s : (d : D) → J d → ℂ) (y : L → B → ℂ) (z : L → C → ℂ)
    (ε δ : ℂ) (hδ : δ ≠ 0) (c : Sigma J) :
    ((literalBCBank V₀ V₁ owner nb s y z ε).map (evalRingHom δ)).col c ∈
      trueTangentSpan (fun l => radialFactor (base l) (actualAffineV V₀ V₁ ε l) δ) y z := by
  let W := trueTangentSpan (fun l => radialFactor (base l) (actualAffineV V₀ V₁ ε l) δ) y z
  have h := W.smul_mem (s c.1 c.2)⁻¹
    (radial_BC_member base (actualAffineV V₀ V₁ ε) y z
      (owner c.1) (nb c.1 c.2) (hb c.1 c.2) hδ)
  convert h using 1
  funext p
  simp only [Matrix.col, Matrix.transpose_apply, Matrix.map_apply, literalBCBank,
    Polynomial.coe_evalRingHom, eval_C, Pi.smul_apply, smul_eq_mul]

theorem literalBCBank_readback {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : L → A → ℂ) (owner : D → L) (nb : (d : D) → J d → L)
    (s : (d : D) → J d → ℂ) (y : L → B → ℂ) (z : L → C → ℂ)
    (ε δ : ℂ) (c : Sigma J) (r : SixOneLiteralOwner.ownerIndex A C K) :
    SixOneLiteralOwner.flatOwnerQ P
      (((literalBCBank V₀ V₁ owner nb s y z ε).map (evalRingHom δ)).col c) r =
    (s c.1 c.2)⁻¹ * (V₀ (nb c.1 c.2) r.1 - V₀ (owner c.1) r.1) *
      P r.1 (y (nb c.1 c.2)) r.2.1 * z (owner c.1) r.2.2 +
    ε * ((s c.1 c.2)⁻¹ * (V₁ (nb c.1 c.2) r.1 - V₁ (owner c.1) r.1) *
      P r.1 (y (nb c.1 c.2)) r.2.1 * z (owner c.1) r.2.2) := by
  let u := nb c.1 c.2
  let v := owner c.1
  have hcol :
    ((literalBCBank V₀ V₁ owner nb s y z ε).map (evalRingHom δ)).col c =
    (s c.1 c.2)⁻¹ • (fun q : A × B × C =>
      ((V₀ u q.1 - V₀ v q.1) + ε * (V₁ u q.1 - V₁ v q.1)) * y u q.2.1 * z v q.2.2) := by
    funext q
    simp only [Matrix.col,Matrix.transpose_apply,Matrix.map_apply,literalBCBank,
      Polynomial.coe_evalRingHom, eval_C,Pi.smul_apply,smul_eq_mul,
      simpleTensor,actualAffineV,Pi.sub_apply,Pi.add_apply,u,v]
    ring
  rw [hcol]
  exact SixOneLiteralOwner.rawBC_pair_projected P (V₀ u - V₀ v) (V₁ u - V₁ v)
    (y u) (z v) (s c.1 c.2) ε r

#print axioms literalBCBank_mem
#print axioms literalBCBank_readback
end
end RectangularH3.FirstAxes.SixOne
