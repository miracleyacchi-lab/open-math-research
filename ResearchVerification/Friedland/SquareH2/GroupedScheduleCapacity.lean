import ResearchVerification.Friedland.SquareH2.PairGroupedDetector
import ResearchVerification.Friedland.SquareGroupedArithmetic

/-! Interface between the original variable-slack grouped schedule
and the sharp projective pair detector. The outgoing label count is
B=sum g, the repeated-slope carry is S=sum g(g-1), and the actual
detector capacity is d B+S=sum g(g+d-1). All of these counts refer
to the same groups; no new labels are spent. -/

namespace ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity

open MvPolynomial
open scoped BigOperators

variable {R K I J : Type}

def outgoingCount [Fintype R] (g : R → ℕ) : ℕ :=
  ∑ r,g r

def carry [Fintype R] (g : R → ℕ) : ℕ :=
  ∑ r,g r*(g r-1)

theorem capacity_eq [Fintype R] (d : ℕ) (g : R → ℕ) :
    (∑ r,g r*(g r+d-1))=d*outgoingCount g+carry g := by
  classical
  unfold outgoingCount carry
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : g r=0
  · simp [h]
  · have H : g r+d-1=d+(g r-1) := by omega
    rw [H,Nat.mul_add,Nat.mul_comm (g r) d]

theorem pair_capacity [Fintype R] (g : R → ℕ) :
    (∑ r,g r*(g r+1))=2*outgoingCount g+carry g := by
  have H := capacity_eq 2 g
  have h (r : R) : g r+2-1=g r+1 := by omega
  simpa only [h] using H

theorem triple_capacity [Fintype R] (g : R → ℕ) :
    (∑ r,g r*(g r+2))=3*outgoingCount g+carry g := by
  have H := capacity_eq 3 g
  have h (r : R) : g r+3-1=g r+2 := by omega
  simpa only [h] using H

/-- The uniform intrinsic minrank threshold 2G-1 implies both
actual pencil hypotheses for all outgoing pair groups with
2 <= g <= G. -/
theorem pair_rank_threshold {G g H : ℕ}
    (hg : 2 ≤ g) (hG : g ≤ G) (hH : 2*G-1 ≤ H) :
    2*g-1 ≤ H ∧ g+1 ≤ H := by omega

/-- The sharp grouped detector is now stated using the exact
outgoing count B and incoming carry S of the existing schedule,
not a new independently chosen rank or point budget. -/
theorem pair_schedule_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (T : ProjectiveLinearRadial.Coeff K J I 2)
    (a b : R → Fin 2 → ℂ)
    (hdir : ∀ r,a r ≠ 0)
    (hpencil : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : carry (fun r => Fintype.card (L r))=S)
    (hdim : Fintype.card K ≤ 2*B+S) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        eval (fun t : Σ r,L r × (J ⊕ I) =>
          GroupChartComposition.actual (y t.1) (z t.1) t.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ v : Fin 2 → ℂ,v ≠ 0 →
            2*G-1 ≤ (MultiRadialSelection.combination
              (ProjectiveLinearRadial.value T f) v).rank) →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (ProjectiveLinearRadial.value T f) (a r))
            (MultiRadialSelection.combination (ProjectiveLinearRadial.value T f) (b r))
            (y r) (z r)) →
          f=0 := by
  have hc : Fintype.card K ≤
      ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1) := by
    rw [pair_capacity (fun r => Fintype.card (L r)),hB,hS]
    exact hdim
  obtain ⟨H,hH,hgood⟩ := PairGroupedDetector.grouped_open L T a b hdir hpencil
    (fun r => 2*Fintype.card (L r)-1) (fun r => Fintype.card (L r)+1)
    hg (fun _ => le_rfl) (fun _ => le_rfl) hc
  refine ⟨H,hH,?_⟩
  intro y z hv f hmin hi
  apply hgood y z hv f _ hi
  intro r v hn
  exact pair_rank_threshold (hg r) (hG r) (hmin v hn)

#print axioms capacity_eq
#print axioms pair_capacity
#print axioms triple_capacity
#print axioms pair_schedule_open

end ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity
