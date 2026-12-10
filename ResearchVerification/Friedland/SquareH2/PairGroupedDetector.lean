import ResearchVerification.Friedland.SquareH2.SharedPairGroups
import ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

/-! The sharp grouped pair detector on a fixed actual linear
coefficient family. Projectivize a nonzero coefficient at q and
use the same projective parameters for every disjoint outgoing
group. The common scale preserves the genuine pencil ranks and
the coupled equations. No independent quotient entries are used.

In particular dim <= sum_g g(g+1) is sufficient, not a strict
dimension bound on the original linear space. The needed strict
bound is obtained by removing one projective coordinate. -/

namespace ResearchVerification.Friedland.SquareH2.PairGroupedDetector

open MvPolynomial Matrix
open ProjectiveLinearRadial
open scoped BigOperators

variable {K I J R : Type}

noncomputable def contractPoly {P : Type}
    (F : MultiRadialPairCharts.Family P J I 2) (a : Fin 2 → ℂ)
    (i : I) (j : J) : MvPolynomial P ℂ :=
  ∑ l,MvPolynomial.C (a l)*F l j i

theorem eval_contract {P : Type}
    (F : MultiRadialPairCharts.Family P J I 2) (a : Fin 2 → ℂ)
    (x : P → ℂ) :
    (fun i j => eval x (contractPoly F a i j))=
      MultiRadialSelection.combination (MultiRadialPairCharts.evalFamily F x) a := by
  funext i j
  simp only [contractPoly,map_sum,map_mul,eval_C,
    MultiRadialSelection.combination,MultiRadialPairCharts.evalFamily]

/-- Multiplying the whole coefficient family by one nonzero scalar
multiplies every contraction by that scalar. -/
theorem combination_scale (F : Fin 2 → J → I → ℂ)
    (a : Fin 2 → ℂ) (c : ℂ) :
    MultiRadialSelection.combination (fun l j i => c*F l j i) a=
      c • MultiRadialSelection.combination F a := by
  ext i j
  change (∑ l,a l*(c*F l j i))=c*(∑ l,a l*F l j i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem pencil_eq (F : Fin 2 → J → I → ℂ)
    (a b : Fin 2 → ℂ) (mu : ℂ) :
    MultiRadialSelection.combination F b -
        mu • MultiRadialSelection.combination F a=
      MultiRadialSelection.combination F (fun l => b l-mu*a l) := by
  ext i j
  change (∑ l,b l*F l j i)-mu*(∑ l,a l*F l j i)=
    ∑ l,(b l-mu*a l)*F l j i
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem incident_scale {L : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) (y : L → J → ℂ) (z : L → I → ℂ)
    (c : ℂ) (h : GroupChartCover.Incident A B y z) :
    GroupChartCover.Incident (c • A) (c • B) y z := by
  constructor
  · intro i j
    rw [Matrix.smul_mulVec,smul_dotProduct,h.1 i j,smul_zero]
  · intro i
    rw [Matrix.smul_mulVec,smul_dotProduct,h.2 i,smul_zero]

/-- The projective chart specializes to the actual contracted
matrix, scaled by the single chosen coefficient. -/
theorem projective_contract [Fintype K]
    (B : Coeff K J I 2) (f : K → ℂ) (q : K) (hq : f q ≠ 0)
    (a : Fin 2 → ℂ) :
    (fun i j => eval (fun t : Param q => f t.val/f q)
      (contractPoly (chart B q) a i j))=
      (f q)⁻¹ • MultiRadialSelection.combination (value B f) a := by
  rw [eval_contract,chart_eval B f q hq,combination_scale]

/-- A nonempty open of outgoing long factors kills all coefficient
vectors in the actual fixed linear family having the stated
contraction rank bounds and obeying the coupled equations.
The two directions of every group are fixed before the
coefficients are chosen. -/
theorem grouped_open [Fintype K] [Fintype R] [Fintype I] [Fintype J]
    (L : R → Type) [∀ r,Fintype (L r)]
    (B : Coeff K J I 2) (a b : R → Fin 2 → ℂ)
    (hdir : ∀ r,a r ≠ 0)
    (hpencil : ∀ r (mu : ℂ),(fun l => b r l-mu*a r l) ≠ 0)
    (N p : R → ℕ)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hN : ∀ r,2*Fintype.card (L r)-1 ≤ N r)
    (hp : ∀ r,Fintype.card (L r)+1 ≤ p r)
    (hdim : Fintype.card K ≤ ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1)) :
    ∃ H : MvPolynomial (Σ r,L r × (J ⊕ I)) ℂ,H ≠ 0 ∧
      ∀ (y : ∀ r,L r → J → ℂ) (z : ∀ r,L r → I → ℂ),
        eval (fun t : Σ r,L r × (J ⊕ I) =>
          GroupChartComposition.actual (y t.1) (z t.1) t.2) H ≠ 0 →
        ∀ f : K → ℂ,
          (∀ r (v : Fin 2 → ℂ),v ≠ 0 →
            N r ≤ (MultiRadialSelection.combination (value B f) v).rank ∧
            p r ≤ (MultiRadialSelection.combination (value B f) v).rank) →
          (∀ r,GroupChartCover.Incident
            (MultiRadialSelection.combination (value B f) (a r))
            (MultiRadialSelection.combination (value B f) (b r)) (y r) (z r)) →
          f=0 := by
  classical
  have hb (q : K) : Fintype.card (Param q) <
      ∑ r,Fintype.card (L r)*(Fintype.card (L r)+1) := by
    rw [param_card]
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  choose Q hQ hbad using fun q : K =>
    SharedPairGroups.exclusion L
      (fun r => contractPoly (chart B q) (a r))
      (fun r => contractPoly (chart B q) (b r))
      N p hg hN hp (hb q)
  refine ⟨∏ q,Q q,Finset.prod_ne_zero_iff.mpr (fun q _ => hQ q),?_⟩
  intro y z hgood f hmin hinc
  rw [map_prod] at hgood
  by_contra hf
  have hex : ∃ q,f q ≠ 0 := by
    by_contra! H
    exact hf (funext H)
  obtain ⟨q,hq⟩ := hex
  let x : Param q → ℂ := fun t => f t.val/f q
  let c : ℂ := (f q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have hA (r : R) :
      (fun i j => eval x (contractPoly (chart B q) (a r) i j))=
        c • MultiRadialSelection.combination (value B f) (a r) :=
    projective_contract B f q hq (a r)
  have hB (r : R) :
      (fun i j => eval x (contractPoly (chart B q) (b r) i j))=
        c • MultiRadialSelection.combination (value B f) (b r) :=
    projective_contract B f q hq (b r)
  have hrA (r : R) : N r ≤ Matrix.rank
      (fun i j => eval x (contractPoly (chart B q) (a r) i j)) := by
    rw [hA r,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hc)]
    exact (hmin r (a r) (hdir r)).1
  have hrB (r : R) (mu : ℂ) : p r ≤ Matrix.rank
      (fun i j => eval x (contractPoly (chart B q) (b r) i j)-
        mu*eval x (contractPoly (chart B q) (a r) i j)) := by
    change p r ≤ Matrix.rank
      (((fun i j => eval x (contractPoly (chart B q) (b r) i j)) : Matrix I J ℂ)-
        mu • ((fun i j => eval x (contractPoly (chart B q) (a r) i j)) : Matrix I J ℂ))
    rw [hA r,hB r]
    have he : c • MultiRadialSelection.combination (value B f) (b r)-
        mu • (c • MultiRadialSelection.combination (value B f) (a r))=
        c • (MultiRadialSelection.combination (value B f) (b r)-
          mu • MultiRadialSelection.combination (value B f) (a r)) := by
      rw [smul_sub,smul_smul,smul_smul,mul_comm mu c]
    change p r ≤ Matrix.rank
      (c • MultiRadialSelection.combination (value B f) (b r) -
        mu • (c • MultiRadialSelection.combination (value B f) (a r)))
    calc
      p r ≤ (MultiRadialSelection.combination (value B f)
          (fun l => b r l-mu*a r l)).rank := (hmin r _ (hpencil r mu)).2
      _ = (MultiRadialSelection.combination (value B f) (b r) -
          mu • MultiRadialSelection.combination (value B f) (a r)).rank :=
        congrArg Matrix.rank (pencil_eq (value B f) (a r) (b r) mu).symm
      _ = (c • (MultiRadialSelection.combination (value B f) (b r) -
          mu • MultiRadialSelection.combination (value B f) (a r))).rank :=
        (Matrix.rank_smul_of_mem_nonZeroDivisors _
          (mem_nonZeroDivisors_of_ne_zero hc)).symm
      _ = _ := congrArg Matrix.rank he.symm
  have hi (r : R) : GroupChartCover.Incident
      (fun i j => eval x (contractPoly (chart B q) (a r) i j))
      (fun i j => eval x (contractPoly (chart B q) (b r) i j)) (y r) (z r) := by
    rw [hA r,hB r]
    exact incident_scale _ _ _ _ c (hinc r)
  exact (Finset.prod_ne_zero_iff.mp hgood q (Finset.mem_univ q))
    (hbad q x y z hrA hrB hi)

#print axioms eval_contract
#print axioms projective_contract
#print axioms grouped_open

end ResearchVerification.Friedland.SquareH2.PairGroupedDetector
