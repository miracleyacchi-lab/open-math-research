import ProjectiveAnnihilator

/-! A moving quotient of literal products to first order. The matrix jet is
stored as two matrices, so neither a large truncated polynomial type nor a
full power-series library is needed. Multiplication is modulo ε². -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K I J D X Y O : Type*} [Field K]

abbrev Jet (I J K : Type*) := Matrix I J K × Matrix I J K

/-- First-order product, with the ordinary Leibniz coefficient. -/
def jetMul [Fintype J] {C : Type*} (a : Jet I J K) (b : Jet J C K) : Jet I C K :=
  (a.1*b.1,a.2*b.1+a.1*b.2)

/-- Linearized quotient with arbitrary infinitesimal frame change. -/
def quotientDerivative [Fintype I] [Fintype D] (Q : Matrix D I K) (V J : Matrix I I K)
    (F : Matrix D D K) : Matrix D I K :=
  F*Q - Q*V*J

/-- Correct differentiated multiplication, including the frame term. -/
theorem quotient_jet [DecidableEq I] [Fintype I] [Fintype D]
    (B V J : Matrix I I K) (hJB : J*B=1)
    (Q : Matrix D I K) (F : Matrix D D K) :
    jetMul (Q,quotientDerivative Q V J F) (B,V) = (Q*B,F*(Q*B)) := by
  unfold jetMul quotientDerivative
  simp only [Matrix.sub_mul,Matrix.mul_assoc F,Matrix.mul_assoc (Q*V),hJB,
    Matrix.mul_one,sub_add_cancel]

/-- Move the two factors of the actual rank-one product. -/
def product (x : X → K) (y : Y → K) : X × Y → K := fun ij => x ij.1 * y ij.2

def productVelocity (x u : X → K) (y v : Y → K) : X × Y → K :=
  product u y + product x v

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype D]

theorem mulVec_column {R S C : Type*} [Fintype S]
    (A : Matrix R S K) (B : Matrix S C K) (j : C) :
    A *ᵥ B.col j = (A*B).col j := by
  funext i
  rfl

/-- The first-order quotient kills the literal moving product at every
owner simultaneously. Owner velocities (u,v) may be arbitrary. -/
theorem genuine_moving_owners (sel : O ↪ X×Y)
    (B V J : Matrix (X×Y) (X×Y) K) (hJB : J*B=1)
    (Q : Matrix D (X×Y) K) (F : Matrix D D K)
    (x u : O → X → K) (y v : O → Y → K)
    (hB : ∀ o, B.col (sel o) = product (x o) (y o))
    (hV : ∀ o, V.col (sel o) = productVelocity (x o) (u o) (y o) (v o))
    (hk : ∀ o, (Q*B).col (sel o) = 0) :
    ∀ o, Q *ᵥ product (x o) (y o) = 0 ∧
      (quotientDerivative Q V J F) *ᵥ product (x o) (y o) +
        Q *ᵥ productVelocity (x o) (u o) (y o) (v o) = 0 := by
  intro o
  have h := congrArg Prod.snd (quotient_jet B V J hJB Q F)
  rw [← hB,← hV,mulVec_column,mulVec_column,mulVec_column]
  refine ⟨hk o,?_⟩
  change quotientDerivative Q V J F * B + Q*V = F*(Q*B) at h
  have hg := congrArg (fun M : Matrix D (X×Y) K => M.col (sel o)) h
  change _ + _ = (F*(Q*B)).col (sel o) at hg
  rwa [← mulVec_column,hk,Matrix.mulVec_zero] at hg

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype D] in
/-- Non-owner chart velocities can be fixed to zero. -/
theorem choose_velocities (sel : O ↪ X×Y) (x u : O → X → K) (y v : O → Y → K) :
    ∃ V : Matrix (X×Y) (X×Y) K,
      ∀ o, V.col (sel o) = productVelocity (x o) (u o) (y o) (v o) := by
  let vel : O → X×Y → K := fun o => productVelocity (x o) (u o) (y o) (v o)
  exact ⟨of (fun ij j => Function.extend sel vel 0 j ij),
    fun o => funext (fun ij => congrFun (sel.injective.extend_apply vel 0 o) ij)⟩

#print axioms quotient_jet
#print axioms genuine_moving_owners
#print axioms choose_velocities
end
end RectangularH3.Projective
