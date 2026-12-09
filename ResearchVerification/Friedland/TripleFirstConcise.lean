import ResearchVerification.Friedland.TripleUnmarkedCharts
import ResearchVerification.Friedland.SparseRadialExclusion

/-! First-conciseness for the square H2 triple rank strata.
For the range used by the paper it is enough to use 2(m-1)
external radial pairs, rather than the sharper m-1 star/matching
detector of lost-support-first-conciseness/PROOF.md.
The original applications have r0 >= 3m+2 and m own marks.
All first-axis directions, including the marked ones, are covered. -/

namespace ResearchVerification.Friedland.TripleFirstConcise

open TripleOwnConormal TripleDirectionCharts TripleSecantGeometry TripleUnmarkedCharts
open scoped BigOperators

variable {m : ℕ}

theorem secant_smul (s t : Fin m → ℂ) (c : ℂ) (x : Vec) (i j : Fin m) :
    secantEval s t (fun l => c*x l) i j=c*secantEval s t x i j := by
  unfold secantEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem marked_cells_card (s t : Fin m → ℂ) (hg : Good s t) (k : Fin m) :
    (lostCells s t (head s t k)).card=2*(m-1) := by
  classical
  let S := lostCells s t (head s t k)
  let e : {p : Fin m × Fin m // p ∈ S} ≃ Lost s t (head s t k) := {
    toFun := fun p => ⟨p.val,(mem_lostCells s t (head s t k) p.val.1 p.val.2).mp p.property⟩
    invFun := fun p => ⟨p.val,(mem_lostCells s t (head s t k) p.val.1 p.val.2).mpr p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have H := Nat.card_congr e
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at H
  change (lostCells s t (head s t k)).card = Nat.card (Lost s t (head s t k)) at H
  rw [H,marked_lost_card s t hg.2.1 k,Fintype.card_fin]

/-- Uniform cardinal bound, not merely a generic-direction assertion. -/
theorem lost_bound (s t : Fin m → ℂ) (hg : Good s t) (hm : 3 ≤ m)
    (x : Vec) (hx : x ≠ 0) :
    (lostCells s t x).card ≤ 2*(m-1) := by
  classical
  by_cases hu : Unmarked s t x
  · have H := lost_cells_bound s t x
    have h := lost_edges_card s t hg x hx hu
    omega
  · have hm' : ∃ (k : Fin m) (c : ℂ),x=fun l => c*head s t k l := by
      by_contra! h
      exact hu h
    obtain ⟨k,c,H⟩ := hm'
    have hc : c ≠ 0 := by
      intro he
      apply hx
      rw [H]
      funext l
      simp [he]
    have he : lostCells s t x=lostCells s t (head s t k) := by
      ext p
      obtain ⟨i,j⟩ := p
      rw [mem_lostCells,mem_lostCells,H,secant_smul]
      exact and_congr_right (fun _ => ⟨fun h => (mul_eq_zero.mp h).resolve_left hc,
        fun h => by rw [h,mul_zero]⟩)
    rw [he,marked_cells_card s t hg k]

/-- A zero contraction forces every slice of the original tensor
to be supported on the actual lost secants. -/
theorem slice_zero_outside (s t : Fin m → ℂ) (hs : Function.Injective s)
    (F : Tensor (Fin m)) (hF : Conditions s t F)
    (x : Vec) (hQ : contraction F x=0)
    (l : Fin 3) (i j : Fin m) (hnot : (i,j) ∉ lostCells s t x) :
    F (l,i,j)=0 := by
  by_cases hij : i=j
  · subst j
    exact hF.1 i l
  · have hn : secantEval s t x i j ≠ 0 := by
      intro hz
      exact hnot ((mem_lostCells s t x i j).mpr ⟨hij,hz⟩)
    have hr := recover_last s t F hF x i j hn
    rw [hQ] at hr
    have hlast : F (2,i,j)=0 := by simpa using hr
    have H := scaled_cell s t F hF i j l
    rw [hlast,zero_mul] at H
    have hd : s j-s i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hs h).symm)
    exact (mul_eq_zero.mp H).resolve_left hd

/-- The actual same radial tuple excludes zero contractions for every
nonzero first direction and every tensor satisfying all own marks.
The tensor and direction are quantified AFTER the tuple. -/
theorem exists_first_concise (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (E : ℕ) (hE : 2*(m-1) ≤ E) :
    ∃ Y Z : Fin E → Fin m → ℂ,
      ∀ (F : Tensor (Fin m)), Conditions s t F →
        (∀ r l,(∑ i,∑ j,F (l,i,j)*Y r i*Z r j)=0) →
        ∀ x : Vec,x ≠ 0 → contraction F x=0 → F=0 := by
  classical
  obtain ⟨Y,Z,hdet⟩ := SparseRadialExclusion.simultaneous_sparse
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨Y,Z,?_⟩
  intro F hF hrad x hx hQ
  have hcard : (lostCells s t x).card ≤ Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (lost_bound s t hg hm x hx).trans hE
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hdet (lostCells s t x) _ hcard
    · intro p hp
      exact slice_zero_outside s t hg.1 F hF x hQ l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)

#print axioms lost_bound
#print axioms slice_zero_outside
#print axioms exists_first_concise

end ResearchVerification.Friedland.TripleFirstConcise
