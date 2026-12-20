import SixOneLiteralOrdinaryAB
import SixOneLiteralBCBank
import SixOneLiteralSubbank
import SixOneLiteralOwnC
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace RectangularH3.FirstAxes.SixOne
open Polynomial Matrix
open scoped BigOperators Matrix
noncomputable section

variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {L : A → Type*} {D : Type*} {J : D → Type*}

abbrev PhysicalS (L₀ : Type*) (A B C : Type*) (J₀ : Type*) :=
  (L₀ × C) ⊕ (((L₀ × A) ⊕ (L₀ × B)) ⊕ J₀)

def actualSixOneM
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (ε : ℂ) :
    Matrix (A × B × C) (PhysicalS (Sigma L) A B C (Sigma J)) ℂ[X] :=
  let v := actualAffineV V₀ V₁ ε
  Matrix.fromCols (literalOwnC v y) (Matrix.fromCols
    (Matrix.fromCols (literalOrdinaryA y z) (literalOrdinaryB ownRadialBase v z))
    (literalBCBank V₀ V₁ owner nb s y z ε))

theorem actualSixOneM_hActual
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (hb : ∀ d j, ownRadialBase (nb d j) = ownRadialBase (owner d))
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (ε δ : ℂ) (hδ : δ ≠ 0) (c : PhysicalS (Sigma L) A B C (Sigma J)) :
    ((actualSixOneM V₀ V₁ owner nb s y z ε).map (evalRingHom δ)).col c ∈
      trueTangentSpan (fun l => radialFactor (ownRadialBase l) (actualAffineV V₀ V₁ ε l) δ) y z := by
  rcases c with c | (c | c) | c
  · exact literalOwnC_actual _ y z δ c
  · exact literalOrdinaryA_mem _ _ y z δ c
  · exact literalOrdinaryB_mem _ _ y z δ c
  · exact literalBCBank_mem _ _ _ _ _ hb s y z ε δ hδ c

open SixOneLiteralOwner
def actualSixOneO {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) :
    Matrix (ownerIndex A C K) ((Sigma L × A) ⊕ (Sigma L × B)) ℂ :=
  Matrix.fromCols (fun r c => if r.1=c.2 then P r.1 (y c.1) r.2.1 * z c.1 r.2.2 else 0)
    (fun r c => ownRadialBase c.1 r.1 * P r.1 (fun b => if b=c.2 then 1 else 0) r.2.1 * z c.1 r.2.2)

omit [DecidableEq C] in
def actualSixOneProjectedBC {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) :
    Matrix (ownerIndex A C K) (Sigma J) ℂ :=
  fun r c => (s c.1 c.2)⁻¹ * (V (nb c.1 c.2) r.1 - V (owner c.1) r.1) *
    P r.1 (y (nb c.1 c.2)) r.2.1 * z (owner c.1) r.2.2

theorem actualSixOneM_hfactor [Fintype A] [Fintype B] [Fintype C] [∀ i,Fintype (L i)]
    [Fintype D] [∀ i,Fintype (J i)] {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (ε : ℂ) (x : (((Sigma L × A) ⊕ (Sigma L × B)) ⊕ Sigma J) → ℂ) :
    ∃ w, flatOwnerQ P (((actualSixOneM V₀ V₁ owner nb s y z ε).map
      (evalRingHom 0)).mulVec w) =
      (Matrix.fromCols (actualSixOneO P y z)
        (actualSixOneProjectedBC P V₀ owner nb s y z +
          ε • actualSixOneProjectedBC P V₁ owner nb s y z)).mulVec x := by
  let v := actualAffineV V₀ V₁ ε
  let N := ((Matrix.fromCols (Matrix.fromCols (literalOrdinaryA y z)
    (literalOrdinaryB ownRadialBase v z)) (literalBCBank V₀ V₁ owner nb s y z ε)).map
      (evalRingHom 0))
  have he : ((actualSixOneM V₀ V₁ owner nb s y z ε).map (evalRingHom 0)) =
      Matrix.fromCols ((literalOwnC v y).map (evalRingHom 0)) N := by
    ext i j
    cases j <;> rfl
  rw [he]
  refine ⟨Sum.elim 0 x, SixOneLiteralSubbank.use_projected_physical_subbank
    (flatOwnerQ P) _ N _ ?_ x⟩
  intro j
  funext r
  rcases j with (j|j)|j
  · exact literalOrdinaryA_readback P y z 0 j r
  · exact literalOrdinaryB_readback P ownRadialBase v z j r
  · exact literalBCBank_readback P V₀ V₁ owner nb s y z ε 0 j r

theorem actualSixOneM_howner [Fintype A] [Fintype B] [Fintype C] [∀ i,Fintype (L i)]
    [Fintype D] [∀ i,Fintype (J i)] {K : A → Type*}
    (P : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (Y : (i : A) → Module.Basis (L i) ℂ (LinearMap.ker (P i)))
    (z : Sigma L → C → ℂ) (ε : ℂ) (T : A × B × C → ℂ)
    (hT : flatOwnerQ P T = 0) :
    ∃ w, ((actualSixOneM V₀ V₁ owner nb s (fun l => (Y l.1 l.2).val) z ε).map
      (evalRingHom 0)).mulVec w = T := by
  let y : Sigma L → B → ℂ := fun l => (Y l.1 l.2).val
  let v := actualAffineV V₀ V₁ ε
  let N := ((Matrix.fromCols (Matrix.fromCols (literalOrdinaryA y z)
    (literalOrdinaryB ownRadialBase v z)) (literalBCBank V₀ V₁ owner nb s y z ε)).map
      (evalRingHom 0))
  have he : ((actualSixOneM V₀ V₁ owner nb s y z ε).map (evalRingHom 0)) =
      Matrix.fromCols ((literalOwnC v y).map (evalRingHom 0)) N := by
    ext i j
    cases j <;> rfl
  obtain ⟨u, hu⟩ := literalOwnC_howner P Y v T ((flatOwnerQ_zero P T).mp hT)
  rw [he]
  refine ⟨Sum.elim u 0,?_⟩
  rw [SixOneLiteralSubbank.extend_kernel_in_physical_subbank]
  exact hu

#print axioms actualSixOneM_hActual
#print axioms actualSixOneM_howner
#print axioms actualSixOneM_hfactor
end
end RectangularH3.FirstAxes.SixOne
