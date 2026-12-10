import ResearchVerification.Friedland.TripleUnmarkedCharts

/-! Connect the actual finite direction charts to the actual
projectivized tensor charts. No independent contraction parameters
are counted beyond the genuine low-rank matrix factorization.
For a nonzero contraction of rank at most H in an unmarked direction,
the projective parameter count is strictly below H(2m-H)+4. -/

namespace ResearchVerification.Friedland.TripleUnmarkedRankCover

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry
open TripleUnmarkedCharts MvPolynomial
open scoped BigOperators

variable {m : ℕ}

theorem contraction_div (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    contraction F (fun l => x l/c)=c⁻¹ • contraction F x := by
  ext i j
  change (∑ l,(x l/c)*F (l,i,j))=c⁻¹*(∑ l,x l*F (l,i,j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem contraction_div_rank_le (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    (contraction F (fun l => x l/c)).rank ≤ (contraction F x).rank := by
  have he : contraction F (fun l => x l/c)=
      (c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℂ))*contraction F x := by
    rw [Matrix.smul_mul,Matrix.one_mul,contraction_div]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem contraction_div_nonzero (F : Tensor (Fin m)) (x : Vec) (c : ℂ)
    (hc : c ≠ 0) (hx : contraction F x ≠ 0) :
    contraction F (fun l => x l/c) ≠ 0 := by
  intro hz
  apply hx
  rw [contraction_div] at hz
  ext i j
  have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M i j) hz
  change c⁻¹*contraction F x i j=0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc)

abbrev Params (p : Pattern m) {h : ℕ} (e : Fin h ↪ Fin m)
    (q : Fin h × Fin m) (L : Finset (Fin m × Fin m)) :=
  TripleSecantPolynomialChart.Param (Param p) e q L

noncomputable def tensorChart (s t : Fin m → ℂ)
    (p : Pattern m) {h : ℕ} (e : Fin h ↪ Fin m)
    (q : Fin h × Fin m) (L : Finset (Fin m × Fin m))
    (l : Fin 3) (i j : Fin m) : MvPolynomial (Params p e q L) ℂ :=
  TripleSecantPolynomialChart.tensorChart s t e q L (chart s t p) l i j

set_option maxHeartbeats 500000 in
/-- Every actual tensor with a nonzero low-rank contraction at
an unmarked direction lies projectively in one of these finite
patterns. All parameters are counted, including the lost cells.
This is the unmarked stratum of the paper's three-plane dimension
bound, not a proof of the radial incidence exclusion itself. -/
theorem covers_nonzero (s t : Fin m → ℂ) (hg : Good s t)
    (F : Tensor (Fin m)) (hF : Conditions s t F) (x : Vec)
    (hx : x ≠ 0) (hu : Unmarked s t x) (hQ : contraction F x ≠ 0)
    (H : ℕ) (hm : H ≤ m) (hr : (contraction F x).rank ≤ H) :
    ∃ (p : Pattern m) (L : Finset (Fin m × Fin m)) (h : ℕ)
      (e : Fin h ↪ Fin m) (q : Fin h × Fin m) (c : ℂ),
      h ≤ H ∧ c ≠ 0 ∧
      Nat.card (Params p e q L)<H*(2*m-H)+4 ∧
      ∃ v : Params p e q L → ℂ,
        ∀ l i j,eval v (tensorChart s t p e q L l i j)=c*F (l,i,j) := by
  classical
  obtain ⟨p,u,c,hc,hu',hbudget⟩ := TripleUnmarkedCharts.covers s t hg x hx hu
  let L := lostCells s t x
  let y : Vec := fun l => x l/c
  have hyQ := contraction_div_nonzero F x c hc hQ
  have hyR : (contraction F y).rank ≤ H :=
    (contraction_div_rank_le F x c).trans hr
  have hL : ∀ i j : Fin m,i ≠ j →
      ((i,j) ∈ L ↔ secantEval s t y i j=0) :=
    fun i j hij => lost_exact s t x c hc i j hij
  obtain ⟨e,q,d,hd,v,hv⟩ :=
    TripleSecantPolynomialChart.covers_nonzero s t hg.1 F hF y hyQ
      L hL (chart s t p) u hu'
  refine ⟨p,L,(contraction F y).rank,e,q,d,hyR,hd,?_,v,hv⟩
  have hb := TripleSecantPolynomialChart.unmarked_budget
    (P:=Param p) e q L H hyR (by simpa only [Fintype.card_fin] using hm) hbudget
  simpa only [← Nat.card_eq_fintype_card,Params,Nat.card_fin,two_mul] using hb

#print axioms contraction_div_rank_le
#print axioms covers_nonzero

end ResearchVerification.Friedland.TripleUnmarkedRankCover
