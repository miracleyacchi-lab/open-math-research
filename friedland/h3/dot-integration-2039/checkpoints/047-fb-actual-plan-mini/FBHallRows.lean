import FBHallBalancedQuota
import Mathlib.Data.Fintype.BigOperators

/- Pure row-data interface for the actual integer Plan. The distinguished row
has no marked assignments; every new neutral row has p=u=v=0. No GridSpan claim
is made by the numeric extension alone: mass, expected rank, scanV and all
geometric room checks belong to the separate exact old consumer. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

variable {I K:Type*} [Fintype I] [Fintype K]

def HallRows (a j E:ℕ) (o:I) (q p u v:I→ℕ) : Prop :=
  let m:=a-(j+1)
  let d:=q o
  1≤m ∧ 1≤d ∧ (∀i,0<q i) ∧ (∀i,q i≤d) ∧ p o=0 ∧ u o=0 ∧ v o=0 ∧
  (∑i,q i)=E+j+1 ∧ j*j≤∑i,p i ∧ (∀i,u i+v i≤m) ∧
  (∀i,i≠o→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  balancedHallTest m d j u v

/-- The true Hall gate is unchanged by adding rows with no U or V assignments. -/
theorem balanced_hall_neutral {m d j:ℕ} {u v:I→ℕ}
    (h:balancedHallTest m d j u v) :
    balancedHallTest m d j (Sum.elim u (fun _:K=>0)) (Sum.elim v (fun _:K=>0)) := by
  intro s hs
  simpa [Fintype.sum_sum_type] using h s hs

/-- Append any finite set of actual neutral rows with admissible physical q.
The original q mass increases exactly by their sum, whereas row/column quota
constraints and the explicit Hall proof are preserved. -/
theorem hallRows_neutral {a j E:ℕ} {o:I} {q p u v:I→ℕ}
    (h:HallRows a j E o q p u v) (Q:K→ℕ) (ha:q o≤a)
    (hp:∀x,0<Q x) (top:∀x,Q x≤q o)
    (row:∀x,1+(j+1-Q x)*(q o-1)≤a) :
    HallRows a j (E+∑x,Q x) (Sum.inl o:Sum I K) (Sum.elim q Q)
      (Sum.elim p (fun _:K=>0)) (Sum.elim u (fun _:K=>0)) (Sum.elim v (fun _:K=>0)) := by
  obtain ⟨hm,hd,hpos,htop,po,uo,vo,htotal,hpold,hfit,hrow,hhall⟩:=h
  dsimp only [HallRows,Sum.elim_inl]
  refine ⟨hm,hd,?_,?_,po,uo,vo,?_,?_,?_,?_,balanced_hall_neutral hhall⟩
  · intro i;cases i with
    | inl i=>exact hpos i
    | inr i=>exact hp i
  · intro i;cases i with
    | inl i=>exact htop i
    | inr i=>exact top i
  · rw [Fintype.sum_sum_type];simp only [Sum.elim_inl,Sum.elim_inr]
    omega
  · simpa [Fintype.sum_sum_type] using hpold
  · intro i;cases i with
    | inl i=>exact hfit i
    | inr i=>simp
  · intro i hi;cases i with
    | inl i=>exact hrow i (fun e=>hi (congrArg Sum.inl e))
    | inr i=>simpa using And.intro ha (row i)
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.balanced_hall_neutral
#print axioms RectangularH3.DotFBWeighted.hallRows_neutral
