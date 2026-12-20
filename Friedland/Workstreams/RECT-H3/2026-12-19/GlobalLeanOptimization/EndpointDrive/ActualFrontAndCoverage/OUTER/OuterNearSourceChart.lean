import OuterNearCommonGroup
import OuterNearLiteralSlopeWitness

namespace RectangularH3.PaperOuter44.Receiver
open Matrix MvPolynomial RectangularH3.Packet
noncomputable section
variable {J W K : Type} [Fintype J] [DecidableEq J]

abbrev NearSourceParam (J W K : Type) := (J ⊕ J) ⊕ ((W × J) ⊕ (K × J))

def nearSourceSlope (j : J) : MvPolynomial (NearSourceParam J W K) ℂ := X (.inl (.inl j))
def nearSourceSpeed (j : J) : MvPolynomial (NearSourceParam J W K) ℂ := X (.inl (.inr j))
def nearSourceProjection (k : K) (j : J) : MvPolynomial (NearSourceParam J W K) ℂ :=
  X (.inr (.inr (k,j)))

/-- One common affine chart of zero-sum charges. The distinguished
label is fixed once, not changed separately for different groups. -/
def nearSourceCharge (j₀ : J) (u : W) (j : J) :
    MvPolynomial (NearSourceParam J W K) ℂ :=
  X (.inr (.inl (u,j))) - if j=j₀ then ∑ l : J, X (.inr (.inl (u,l))) else 0

def nearSourceAssignment (s v : J → ℂ) (w : W → J → ℂ) (Y : K → J → ℂ) :
    NearSourceParam J W K → ℂ :=
  Sum.elim (Sum.elim s v) (Sum.elim (fun p => w p.1 p.2) (fun p => Y p.1 p.2))

theorem near_source_chart_realizes (j₀ : J) (s v : J → ℂ) (w : W → J → ℂ)
    (Y : K → J → ℂ) (hw : ∀ u, ∑ j, w u j=0) :
    let x := nearSourceAssignment s v w Y
    (eval x ∘ nearSourceSlope = s) ∧ (eval x ∘ nearSourceSpeed = v) ∧
    (∀ u, eval x ∘ nearSourceCharge j₀ u = w u) ∧
    ∀ k, eval x ∘ nearSourceProjection k = Y k := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · funext j
    simp [nearSourceSlope,nearSourceAssignment]
  · funext j
    simp [nearSourceSpeed,nearSourceAssignment]
  · intro u
    funext j
    change eval (nearSourceAssignment s v w Y) (nearSourceCharge j₀ u j) = w u j
    by_cases hj : j=j₀
    · simp [nearSourceCharge,nearSourceAssignment,hj,hw]
    · simp [nearSourceCharge,nearSourceAssignment,hj]
  · intro k
    funext j
    simp [nearSourceProjection,nearSourceAssignment]

theorem near_source_charge_sum (j₀ : J) (u : W) :
    (∑ j : J, nearSourceCharge (K:=K) j₀ u j) = 0 := by
  classical
  simp [nearSourceCharge,Finset.sum_sub_distrib]

#print axioms near_source_chart_realizes
end
end RectangularH3.PaperOuter44.Receiver
