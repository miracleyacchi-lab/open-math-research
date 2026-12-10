import ResearchVerification.Friedland.TripleMarkedRankCharts
import ResearchVerification.Friedland.TripleUnmarkedRankCover
import ResearchVerification.Friedland.TripleMinrankOpen

/-! One finite family covering both marked and unmarked nonzero
low-rank contractions of the actual normalized triple conormal.
The indexed tensors in the charts are projective representatives
of the ORIGINAL tensors, not freely chosen contraction entries. -/

namespace ResearchVerification.Friedland.TripleLowRankCover

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry
open MvPolynomial
open scoped BigOperators

variable {m : ℕ}

def budget (m H : ℕ) : ℕ :=
  max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1))

abbrev Marked (m H : ℕ) :=
  Σ k : Fin m, Σ h : Fin (H+1),
    (Fin h.val ↪ Other k) × (Fin h.val × Other k)

abbrev UnmarkedPattern (m H : ℕ) :=
  TripleUnmarkedCharts.Pattern m × Finset (Fin m × Fin m) ×
    (Σ h : Fin (H+1), (Fin h.val ↪ Fin m) × (Fin h.val × Fin m))

abbrev Pattern (m H : ℕ) := Marked m H ⊕ UnmarkedPattern m H

def Params {H : ℕ} : Pattern m H → Type
  | .inl ⟨_,_,e,q⟩ => TripleMarkedRankCharts.Param e q
  | .inr (p,L,⟨_,e,q⟩) => TripleUnmarkedRankCover.Params p e q L

noncomputable instance {H : ℕ} (p : Pattern m H) : Fintype (Params p) := by
  classical
  rcases p with ⟨k,h,e,q⟩|⟨p,L,h,e,q⟩
  · exact inferInstanceAs (Fintype (TripleMarkedRankCharts.Param e q))
  · exact inferInstanceAs (Fintype (TripleUnmarkedRankCover.Params p e q L))

noncomputable def chart {H : ℕ} (s t : Fin m → ℂ) (p : Pattern m H)
    (l : Fin 3) (i j : Fin m) : MvPolynomial (Params p) ℂ :=
  match p with
  | .inl ⟨_,_,e,q⟩ => TripleMarkedRankCharts.tensorChart s t e q l i j
  | .inr (p,L,⟨_,e,q⟩) => TripleUnmarkedRankCover.tensorChart s t p e q L l i j

theorem contraction_scale (F : Tensor (Fin m)) (x : Vec) (c : ℂ) :
    contraction F (fun l => c*x l)=c • contraction F x := by
  ext i j
  change (∑ l,(c*x l)*F (l,i,j))=c*(∑ l,x l*F (l,i,j))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Nonzero full marked contraction implies nonzero complementary
submatrix since the actual marked row and column vanish. -/
theorem marked_nonzero (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hF : Conditions s t F) (k : Fin m)
    (hn : contraction F (head s t k) ≠ 0) :
    TripleMarkedRankCharts.markedMatrix s t F k ≠ 0 := by
  intro h
  apply hn
  ext i j
  change contraction F (head s t k) i j=0
  by_cases hi : i=k
  · subst i
    exact (marked_zero s t F hF k).1 j
  · by_cases hj : j=k
    · subst j
      exact (marked_zero s t F hF k).2 i
    · exact congrArg (fun M : Matrix (Other k) (Other k) ℂ => M ⟨i,hi⟩ ⟨j,hj⟩) h

set_option maxHeartbeats 800000 in
/-- Uniform projective cover of the low-rank contraction locus.
The parameter bound is strict, as required by algebraic incidence. -/
theorem covers (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t)
    (F : Tensor (Fin m)) (hF : Conditions s t F) (x : Vec)
    (hx : x ≠ 0) (hn : contraction F x ≠ 0)
    (H : ℕ) (hH : H ≤ m-1) (hr : (contraction F x).rank ≤ H) :
    ∃ (p : Pattern m H) (u : Params p → ℂ) (c : ℂ),
      c ≠ 0 ∧ Nat.card (Params p)<budget m H ∧
      ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j) := by
  classical
  by_cases hU : Unmarked s t x
  · obtain ⟨p,L,h,e,q,c,hh,hc,hcard,u,hu⟩ :=
      TripleUnmarkedRankCover.covers_nonzero s t hg F hF x hx hU hn H (by omega) hr
    let a : Pattern m H := .inr (p,L,⟨⟨h,by omega⟩,e,q⟩)
    refine ⟨a,u,c,hc,?_,hu⟩
    change Nat.card (TripleUnmarkedRankCover.Params p e q L)<budget m H
    exact hcard.trans_le (le_max_left _ _)
  · have he : ∃ (k : Fin m) (a : ℂ),x=fun l => a*head s t k l := by
      by_contra! h
      exact hU h
    obtain ⟨k,a,he⟩ := he
    have ha : a ≠ 0 := by
      intro h
      apply hx
      rw [he]
      funext l
      simp [h]
    have hscale : contraction F x=a • contraction F (head s t k) := by
      rw [he,contraction_scale]
    have hhead : contraction F (head s t k) ≠ 0 := by
      intro hz
      apply hn
      rw [hscale,hz,smul_zero]
    have hheadrank : (contraction F (head s t k)).rank ≤ H := by
      rw [hscale,Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero ha)] at hr
      exact hr
    have hMr : Module.finrank ℂ (Submodule.span ℂ
        (Set.range (TripleMarkedRankCharts.markedMatrix s t F k).col)) ≤ H := by
      have hh := (Matrix.rank_submatrix_le (contraction F (head s t k))
        (Subtype.val : Other k → Fin m) (Subtype.val : Other k → Fin m)).trans hheadrank
      rw [Matrix.rank_eq_finrank_span_cols] at hh
      exact hh
    obtain ⟨h,e,q,c,hh,hc,u,hu⟩ :=
      TripleMarkedRankCharts.covers_rank_bound s t hg.1 hg.2.1 F hF k
        (marked_nonzero s t F hF k hhead) H hMr
    let p : Pattern m H := .inl ⟨k,⟨h,Nat.lt_succ_of_le hh⟩,e,q⟩
    refine ⟨p,u,c⁻¹,inv_ne_zero hc,?_,?_⟩
    · change Nat.card (TripleMarkedRankCharts.Param e q)<budget m H
      have hb := TripleMarkedRankCharts.card_lt_bound e q H hh
        (by simpa only [Fintype.card_fin] using hH)
      simp only [← Nat.card_eq_fintype_card,Fintype.card_fin,Nat.card_fin,← two_mul] at hb
      exact hb.trans_le (le_max_right _ _)
    · intro l i j
      change eval u (TripleMarkedRankCharts.tensorChart s t e q l i j)=_
      rw [hu]
      ring

#print axioms marked_nonzero
#print axioms covers

end ResearchVerification.Friedland.TripleLowRankCover
