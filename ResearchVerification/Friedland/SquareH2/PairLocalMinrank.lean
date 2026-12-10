import ResearchVerification.Friedland.PairSupportCardinality
import ResearchVerification.Friedland.SparseRadialExclusion
import ResearchVerification.Friedland.AmbientMinrank
import ResearchVerification.Friedland.SquareH2.ProjectiveLinearRadial

/-! A sufficient pair-local corank gate using actual shared radial
pairs. When the external budget alone excludes scalar matrices
of rank <=1, the exceptional common-factor rank strata are not
needed: zero first contraction is excluded by the exact finite
support of first-rank-one tensors. A nonzero residual pair then
has intrinsic contraction minrank >=2.

This is an alternative sufficient gate, not an assertion that the
weaker carrier-count-only local pair theorem is proved. -/

namespace ResearchVerification.Friedland.SquareH2.PairLocalMinrank

open PairOwnConormal PairRankOneExclusion MvPolynomial
open scoped BigOperators

variable {I U R : Type} [Fintype I] [Fintype U] [Fintype R]

abbrev Points (I U R : Type) := R × (Axis I U ⊕ Axis I U)

def Radial (v : Points I U R → ℂ) (F : Tensor I U) : Prop :=
  ∀ r l,(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0

def contraction (F : Tensor I U) (a : Fin 2 → ℂ) :
    Matrix (Axis I U) (Axis I U) ℂ :=
  fun i j => ∑ l,a l*F (l,i,j)

omit [Fintype I] [Fintype U] [Fintype R] in
/-- A zero contraction at a nonzero direction makes the two
actual slices proportional, including either zero slice. -/
theorem zero_contraction (F : Tensor I U) (a : Fin 2 → ℂ)
    (ha : a ≠ 0) (hz : contraction F a=0) :
    ∃ b c : ℂ,∃ Q : Axis I U × Axis I U → ℂ,
      (b ≠ 0 ∨ c ≠ 0) ∧
      (∀ i j,F (0,i,j)=b*Q (i,j)) ∧
      (∀ i j,F (1,i,j)=c*Q (i,j)) := by
  have h (i j : Axis I U) :
      a 0*F (0,i,j)+a 1*F (1,i,j)=0 := by
    have H := congrArg (fun M : Matrix (Axis I U) (Axis I U) ℂ => M i j) hz
    simpa only [contraction,Fin.sum_univ_two,Matrix.zero_apply] using H
  by_cases h1 : a 1=0
  · have h0 : a 0 ≠ 0 := by
      intro H
      apply ha
      funext l
      fin_cases l
      · exact H
      · exact h1
    refine ⟨0,1,fun p => F (1,p.1,p.2),Or.inr one_ne_zero,?_,?_⟩
    · intro i j
      have H := h i j
      rw [h1,zero_mul,add_zero] at H
      rw [zero_mul]
      exact (mul_eq_zero.mp H).resolve_left h0
    · intro i j
      rw [one_mul]
  · refine ⟨1,-a 0/a 1,fun p => F (0,p.1,p.2),Or.inl one_ne_zero,?_,?_⟩
    · intro i j
      rw [one_mul]
    · intro i j
      calc
        F (1,i,j) = (-a 0*F (0,i,j))/a 1 := by
          apply (eq_div_iff h1).mpr
          linear_combination h i j
        _ = (-a 0/a 1)*F (0,i,j) := by ring

omit [Fintype R] in
theorem contraction_radial (F : Tensor I U) (v : Points I U R → ℂ)
    (h : Radial v F) (a : Fin 2 → ℂ) (r : R) :
    (∑ i,∑ j,contraction F a i j*v (r,.inl i)*v (r,.inr j))=0 := by
  simp only [contraction,Fin.sum_univ_two,add_mul,Finset.sum_add_distrib]
  have H (l : Fin 2) :
      (∑ i : Axis I U,∑ j : Axis I U,
        a l*F (l,i,j)*v (r,.inl i)*v (r,.inr j))=0 := by
    calc
      _ = a l*(∑ i,∑ j,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [h r l,mul_zero]
  rw [H 0,H 1,add_zero]

/-- The open sparse detector kills every proportional pair with
the literal own-mark equations, after selecting its actual support. -/
theorem rank_one_open (t : I → ℂ)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Q : MvPolynomial (Points I U R) ℂ,Q ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F →
          ∀ a : Fin 2 → ℂ,a ≠ 0 → contraction F a=0 → F=0 := by
  classical
  obtain ⟨P,hP,hdet⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Axis I U) (C:=Axis I U) (R:=R)
  refine ⟨P,hP,?_⟩
  intro v hv F hF hr a ha hz
  obtain ⟨b,c,Q,hbc,h0,h1⟩ := zero_contraction F a ha hz
  obtain ⟨g,hg⟩ := rank_one_support t F hF b c Q hbc h0 h1
  let S : Finset (Axis I U × Axis I U) := Finset.univ.filter (good t g)
  let he : {p : Axis I U × Axis I U // p ∈ S} ≃ Support (U:=U) t g := {
    toFun := fun p => ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
    invFun := fun p => ⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hS : S.card ≤ Fintype.card R := by
    calc
      S.card = Nat.card {p : Axis I U × Axis I U // p ∈ S} := by
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = Nat.card (Support (U:=U) t g) := Nat.card_congr he
      _ ≤ _ := hcard g
  have hQ (r : R) : (∑ p : Axis I U × Axis I U,
      Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
    rcases hbc with hb|hc
    · have H := hr r 0
      simp_rw [h0] at H
      have HH : b*(∑ p : Axis I U × Axis I U,
          Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hb
    · have H := hr r 1
      simp_rw [h1] at H
      have HH : c*(∑ p : Axis I U × Axis I U,
          Q p*v (r,.inl p.1)*v (r,.inr p.2))=0 := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hc
  have hzero : Q=0 := hdet v hv S Q hS
    (fun p hp => hg p (fun h => hp (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩))) hQ
  funext p
  obtain ⟨l,i,j⟩ := p
  fin_cases l
  · change F (0,i,j)=0
    simp [h0,hzero]
  · change F (1,i,j)=0
    simp [h1,hzero]

/-- Common-open intrinsic minrank >=2 for every nonzero actual
pair conormal satisfying the external radial equations. -/
theorem minrank_open (t : I → ℂ)
    (hm : 2 ≤ Fintype.card (Axis I U))
    (hamb : Fintype.card (Axis I U)+Fintype.card (Axis I U)-1 ≤ Fintype.card R)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          MultiRadialSelection.Minrank (fun l i j => F (l,i,j)) := by
  obtain ⟨A,hA,hgood⟩ := AmbientMinrank.radial_minrank_open
    (J:=Axis I U) (C:=Axis I U) (R:=R) 1 (by omega)
    (by omega) (by omega) (by simpa only [one_mul] using hamb)
  obtain ⟨B,hB,hsparse⟩ := rank_one_open (R:=R) t hcard
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a ha
  rw [map_mul] at hv
  have he : MultiRadialSelection.combination (fun l i j => F (l,i,j)) a =
      (contraction F a).transpose := rfl
  rw [he,Matrix.rank_transpose]
  by_contra! h
  have hz : contraction F a=0 :=
    hgood v (left_ne_zero_of_mul hv) (contraction F a) (by omega)
      (contraction_radial F v hr a)
  exact hn (hsparse v (right_ne_zero_of_mul hv) F hF hr a ha hz)

#print axioms zero_contraction
#print axioms rank_one_open
#print axioms minrank_open

end ResearchVerification.Friedland.SquareH2.PairLocalMinrank
