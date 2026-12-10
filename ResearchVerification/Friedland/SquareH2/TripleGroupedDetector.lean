import ResearchVerification.Friedland.SquareH2.TripleGroupChartCover
import ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial
import ResearchVerification.Friedland.SquareH2.GroupedScheduleCapacity

/-! Three-plane grouped detector on a fixed actual linear family.
For each outgoing group fix a first-axis basis with its sender
direction first. The actual tensor coefficient vector is
projectivized once, then shared by every group.

The detector capacity is sum g(g+2)=3B+S. This completes the
source interface for the original triple outgoing incidence
argument, not the separate local overmark or global H2 theorem. -/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupedDetector

open Matrix MvPolynomial ProjectiveLinearRadial
open scoped BigOperators

variable {P K I J R : Type}

abbrev Directions := Fin 3 → Fin 3 → ℂ

noncomputable def transform (T : Fin 3 → J → I → ℂ) (D : Directions) :
    Fin 3 → Matrix I J ℂ :=
  fun k i j => ∑ l,D k l*T l j i

noncomputable def poly (T : MultiRadialPairCharts.Family P J I 3) (D : Directions) :
    TripleGroupYPivot.Family P I J :=
  fun k i j => ∑ l,MvPolynomial.C (D k l)*T l j i

theorem eval_poly (T : MultiRadialPairCharts.Family P J I 3)
    (D : Directions) (x : P → ℂ) :
    TripleGroupYPivot.evalFamily (poly T D) x=
      transform (MultiRadialPairCharts.evalFamily T x) D := by
  funext k i j
  simp only [TripleGroupYPivot.evalFamily,poly,map_sum,map_mul,eval_C,
    transform,MultiRadialPairCharts.evalFamily]

theorem transform_scale (T : Fin 3 → J → I → ℂ) (D : Directions) (c : ℂ) :
    transform (fun l j i => c*T l j i) D=fun k => c • transform T D k := by
  funext k i j
  change (∑ l,D k l*(c*T l j i))=c*(∑ l,D k l*T l j i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem projective_eval [Fintype K] (T : Coeff K J I 3)
    (f : K → ℂ) (q : K) (hq : f q ≠ 0) (D : Directions) :
    TripleGroupYPivot.evalFamily (poly (chart T q) D)
      (fun a : Param q => f a.val/f q)=
      fun k => (f q)⁻¹ • transform (value T f) D k := by
  rw [eval_poly,chart_eval T f q hq,transform_scale]

theorem combination_eq (T : Fin 3 → J → I → ℂ) (D : Directions)
    (a : Fin 3 → ℂ) :
    (fun i j => ∑ k,a k*transform T D k i j)=
      MultiRadialSelection.combination T (fun l => ∑ k,a k*D k l) := by
  funext i j
  change (∑ k,a k*∑ l,D k l*T l j i)=
    ∑ l,(∑ k,a k*D k l)*T l j i
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem incident_scale [Fintype I] [Fintype J] {g : ℕ}
    (F : Fin 3 → Matrix I J ℂ) (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (c : ℂ) (h : TripleGroupZPivot.Incident F y z) :
    TripleGroupZPivot.Incident (fun k => c • F k) y z := by
  have H (a : TripleGroupRelations.Ref g) :
      TripleGroupRelations.row (fun k => c • F k) y a =
        c • TripleGroupRelations.row F y a := by
    change (c • F a.2).mulVec (y a.1)=c • (F a.2).mulVec (y a.1)
    rw [Matrix.smul_mulVec]
  constructor
  · intro t i
    rw [H,smul_dotProduct,h.1 t i,smul_zero]
  · intro i l
    rw [H,smul_dotProduct,h.2 i l,smul_zero]

set_option maxHeartbeats 1000000 in
/-- Common open for all nonzero actual coefficient vectors under
the original minrank and grouped schedule budget. -/
theorem grouped_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (T : Coeff K J I 3) (g : R → ℕ) (D : R → Directions)
    (hD : ∀ r (a : Fin 3 → ℂ),a ≠ 0 →
      (fun l => ∑ k,a k*D r k l) ≠ 0)
    (G B S : ℕ)
    (hg : ∀ r,g r ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount g=B)
    (hS : GroupedScheduleCapacity.carry g=S)
    (hdim : Fintype.card K ≤ 3*B+S) :
    ∃ H : MvPolynomial (Σ r,Fin (g r) × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,Fin (g r) → J → ℂ) (z : ∀ r,Fin (g r) → I → ℂ),
        eval (fun a : Σ r,Fin (g r) × (J ⊕ I) =>
          TripleGroupChartCover.actual (y a.1) (z a.1) a.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ a : Fin 3 → ℂ,a ≠ 0 →
            2*G+1 ≤ (MultiRadialSelection.combination (value T f) a).rank) →
          (∀ r,TripleGroupZPivot.Incident (transform (value T f) (D r))
            (y r) (z r)) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q) < ∑ r,g r*(g r+2) := by
    rw [param_card,GroupedScheduleCapacity.triple_capacity g,hB,hS]
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose Q hQ hbad using fun q : K =>
    TripleGroupChartCover.shared_exclusion g (fun _ => 2*G+1)
      (fun r => poly (chart T q) (D r)) (fun r => by have H := hg r; omega) (hb q)
  refine ⟨∏ q,Q q,Finset.prod_ne_zero_iff.mpr (fun q _ => hQ q),?_⟩
  intro y z hv f hmin hinc
  rw [map_prod] at hv
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let x : Param q → ℂ := fun a => f a.val/f q
  let c := (f q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have he (r : R) : TripleGroupYPivot.evalFamily (poly (chart T q) (D r)) x=
      fun k => c • transform (value T f) (D r) k :=
    projective_eval T f q hq (D r)
  have hr (r : R) (a : Fin 3 → ℂ) (ha : a ≠ 0) :
      2*G+1 ≤ Matrix.rank (fun i j => ∑ l,a l*
        eval x (poly (chart T q) (D r) l i j)) := by
    have H : (fun i j => ∑ l,a l*eval x (poly (chart T q) (D r) l i j))=
        c • MultiRadialSelection.combination (value T f)
          (fun l => ∑ k,a k*D r k l) := by
      calc
        _ = fun i j => ∑ l,a l*(TripleGroupYPivot.evalFamily
            (poly (chart T q) (D r)) x l) i j := rfl
        _ = fun i j => ∑ l,a l*(c • transform (value T f) (D r) l) i j := by
          rw [he r]
        _ = _ := by
          rw [← combination_eq]
          funext i j
          change (∑ l,a l*(c*transform (value T f) (D r) l i j))=
            c*(∑ l,a l*transform (value T f) (D r) l i j)
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
    rw [H,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc)]
    exact hmin _ (hD r a ha)
  have hi (r : R) : TripleGroupZPivot.Incident
      (TripleGroupYPivot.evalFamily (poly (chart T q) (D r)) x) (y r) (z r) := by
    rw [he r]
    exact incident_scale _ _ _ c (hinc r)
  exact (Finset.prod_ne_zero_iff.mp hv q (Finset.mem_univ q))
    (hbad q x y z hr hi)

#print axioms combination_eq
#print axioms projective_eval
#print axioms grouped_open

end ResearchVerification.Friedland.SquareH2.TripleGroupedDetector
