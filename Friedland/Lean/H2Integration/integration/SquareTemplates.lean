import SquarePivot
import Diagonal

/-! Compress a family of repeated heads. The core equations are unchanged
by the first-factor rescaling. For a fixed template the Schur complement
is computed only once, before applying the block-dependent multipliers. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness
open Matrix LiteralParameterGlue HeadCoreFiniteKernel
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
local instance templatePrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
variable {a q h k n r : ℕ}

def weightMatrix (a h : ℕ) (w : Fin a → F) : Matrix (Fin (nc a h)) (Fin (nc a h)) F :=
  diagonal (fun j => w (crCode.symm j).1)

theorem weight_action (w : Fin a → F) (v : Fin (nc a h) → F) :
    weightMatrix a h w *ᵥ v=DiagonalStack.coreScale w v := by
  funext j
  simp [weightMatrix,DiagonalStack.coreScale,Matrix.mulVec,dotProduct,diagonal]

def Templates (D : Data F a q h k) (w : Fin q → Fin a → F) (n r : ℕ) : Prop :=
  ∃ (coord : Fin k → Fin a) (u : Fin q → Fin n)
    (B : Fin n → Matrix (Fin (nl a h k)) (Fin (nb a h)) F)
    (W : Fin n → Matrix (Fin (nl a h k)) (Fin (nc a h)) F)
    (p : Fin n → Fin (nb a h) → Fin (nl a h k)) (j : Fin n → Fin r → Fin (nl a h k))
    (e : Fin (nc a h) → Fin (ns a h k) ⊕ Fin q × Fin r),
    LiteralAdaptedEquations.CoordinateMarks D coord ∧ (∀ i t,w i t ≠ 0) ∧
    (∀ i,border (b:=nb a h) (c:=nc a h) (localMatrix D i)=B (u i)) ∧
    (∀ i,center (b:=nb a h) (c:=nc a h) (localMatrix D i)=W (u i)) ∧
    (∀ t, IsUnit ((B t).submatrix (p t) id)) ∧
    IsUnit ((reduced (coreMatrix D) (fun i =>
      schurRows (B (u i)) (W (u i)) (p (u i)) (j (u i)) * weightMatrix a h (w i))).submatrix e id)

theorem from_templates (D : Data F a q h k) (w : Fin q → Fin a → F)
    (H : Templates D w n r) :
    ∀ f,(jointMatrix (DiagonalStack.scale D w)).mulVec f=0 → f=0 := by
  obtain ⟨coord,u,B,W,p,j,e,hm,hn,hB,hW,hp,he⟩ := H
  let R := fun t => schurRows (B t) (W t) (p t) (j t)
  let S := reduced (coreMatrix D) (fun i => R (u i) * weightMatrix a h (w i))
  apply HeadCoreJointLift.kernel
  intro v z hc hz
  rw [DiagonalStack.core_same] at hc
  have act (i : Fin q) :
      B (u i) *ᵥ DiagonalStack.borderScale (w i) (z i) +
      W (u i) *ᵥ DiagonalStack.coreScale (w i) v = 0 := by
    rw [← hB,← hW,← split_mul]
    exact DiagonalStack.move D w coord hm i _ _ (hz i)
  have hs : S *ᵥ v = 0 := by
    funext x
    rcases x with x|⟨i,x⟩
    · exact congrFun hc x
    · let t := u i
      have hh := congrArg (residualRows (B t) (p t) (j t)).mulVec (act i)
      obtain ⟨h₁,h₂⟩ := schur_ok (B t) (W t) (p t) (j t) (hp t)
      rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,h₁,h₂,zero_mulVec,zero_add,mulVec_zero] at hh
      change ((R t * weightMatrix a h (w i)) *ᵥ v) x=0
      rw [← mulVec_mulVec,weight_action]
      exact congrFun hh x
  have hv : v=0 := by
    have hminor : S.submatrix e id *ᵥ v=0 := funext fun i => congrFun hs (e i)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr he) (hminor.trans (mulVec_zero _).symm)
  refine ⟨hv,?_⟩
  intro i
  have hz' := act i
  rw [hv,← weight_action,mulVec_zero,mulVec_zero,add_zero] at hz'
  have hl := congrArg (pivotInv (B (u i)) (p (u i))).mulVec hz'
  rw [mulVec_mulVec,pivot_ok _ _ (hp (u i)),one_mulVec,mulVec_zero] at hl
  funext t
  exact (mul_eq_zero.mp (congrFun hl t)).resolve_left (hn i _)

theorem bounded_templates (m : ℕ) (ha : 2≤a) (hm : m=q*2+h)
    (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k) (w : Fin q → Fin a → ℤ)
    (H : Templates (mapData (Int.castRingHom F) D) (fun i j => (w i j : F)) n r) :
    SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_modular a m q h k ha hm hr (DiagonalStack.scale D w)
  rw [DiagonalStack.map_scale]
  exact from_templates _ _ H
#print axioms from_templates
#print axioms bounded_templates
end
end ResearchVerification.Friedland.SquareH2.PivotWitness
