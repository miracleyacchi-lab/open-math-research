import ResearchVerification.Friedland.TripleFirstConcise
import ResearchVerification.Friedland.AmbientMinrank

/-! Simultaneous first-conciseness and ambient minrank on the
same external long-factor tuple. For E >= 2*m-1, all nonzero
contractions of a nonzero normalized triple conormal have rank >=2.
This supplies the intrinsic two-equation radial incidence stratum
without a separate common-divisor argument. A stronger external
budget E >= 4*m-4 similarly gives minrank >=3.
No use of independently selected, potentially incompatible tuples. -/

namespace ResearchVerification.Friedland.TripleMinrankOpen

open TripleOwnConormal TripleDirectionCharts TripleUnmarkedCharts
open TripleSecantGeometry MvPolynomial
open scoped BigOperators

variable {m E : ℕ}

abbrev Points (m E : ℕ) := Fin E × (Fin m ⊕ Fin m)

def Radial (v : Points m E → ℂ) (F : Tensor (Fin m)) : Prop :=
  ∀ r l,(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0

/-- Contracting the actual three radial equations gives the scalar
radial equation for every first-axis direction. -/
theorem contraction_radial (v : Points m E → ℂ) (F : Tensor (Fin m))
    (hrad : Radial v F) (x : Vec) (r : Fin E) :
    (∑ i,∑ j,contraction F x i j*v (r,.inl i)*v (r,.inr j))=0 := by
  have H : (∑ i : Fin m,∑ j : Fin m,contraction F x i j*v (r,.inl i)*v (r,.inr j))=
      ∑ l : Fin 3,x l*(∑ i : Fin m,∑ j : Fin m,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [contraction,Finset.sum_mul,Finset.mul_sum]
    calc
      _ = ∑ i : Fin m,∑ l : Fin 3,∑ j : Fin m,
          x l*F (l,i,j)*v (r,.inl i)*v (r,.inr j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [H]
  simp [hrad r]

/-- A nonzero polynomial suffices for both intrinsic conclusions.
The ambient budget counts only external pairs, not the fixed own
marks; this theorem does not claim the smaller total-pair gate. -/
theorem minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (H : ℕ) (hH : 0<H) (hHm : H ≤ m)
    (hsparse : 2*(m-1) ≤ E) (hamb : H*(2*m-H) ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hamb'⟩ := AmbientMinrank.radial_minrank_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E) H hH
    (by simpa only [Fintype.card_fin] using hHm)
    (by simpa only [Fintype.card_fin] using hHm)
    (by simpa only [Fintype.card_fin,two_mul] using hamb)
  obtain ⟨B,hB,hsparse'⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  by_contra! hr
  have hzero : contraction F x=0 :=
    hamb' v ha (contraction F x) hr (contraction_radial v F hrad x)
  have hcard : (lostCells s t x).card ≤ Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (TripleFirstConcise.lost_bound s t hg hm x hx).trans hsparse
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hsparse' v hb (lostCells s t x) _ hcard
    · intro p hp
      exact TripleFirstConcise.slice_zero_outside s t hg.1 F hF x hzero l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  apply hn
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)

/-- In the paper's E=r0-m >= 2*m+2 range, the two-equation
intrinsic minimum-rank hypothesis follows by this simpler gate. -/
theorem two_minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hE : 2*m-1 ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank := by
  obtain ⟨Q,hQ,hgood⟩ := minrank_open (E:=E) s t hg hm 1 (by omega) (by omega)
    (by omega) (by simpa using hE)
  refine ⟨Q,hQ,?_⟩
  intro v hv F hF hr hn x hx
  have H := hgood v hv F hF hr hn x hx
  omega

#print axioms contraction_radial
#print axioms minrank_open
#print axioms two_minrank_open

end ResearchVerification.Friedland.TripleMinrankOpen
