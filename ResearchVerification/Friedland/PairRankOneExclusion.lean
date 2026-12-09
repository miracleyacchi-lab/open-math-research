import ResearchVerification.Friedland.PairOwnConormal
import ResearchVerification.Friedland.ScalarSupportDetector

/-! Eliminate all first-rank-one forms in the normalized two-plane
conormal by the actual common radial pair tuple. The only numerical
hypothesis is the cardinality of each exact scalar support. -/

namespace ResearchVerification.Friedland.PairRankOneExclusion

open scoped BigOperators
open PairOwnConormal

variable {I U R : Type}

def allowed (t : I → ℂ) (g : Option I) : Axis I U → Prop
  | .inl i => ∃ j, g=some j ∧ t i=t j
  | .inr _ => True

def good (t : I → ℂ) (g : Option I) (p : Axis I U × Axis I U) : Prop :=
  allowed t g p.1 ∧ allowed t g p.2 ∧
    ∀ i : I, p ≠ (.inl i,.inl i)

abbrev Support (t : I → ℂ) (g : Option I) :=
  {p : Axis I U × Axis I U // good t g p}

def embed (t : I → ℂ) (g : Option I) : Support (U:=U) t g ↪ Axis I U × Axis I U :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- First-rank-one own conormals can only be supported on the unmarked
core or on the core plus one repeated-slope group, excluding its diagonal. -/
theorem rank_one_support (t : I → ℂ) (F : Tensor I U)
    (hF : Conditions t F) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h0 : ∀ j k, F (0,j,k)=a*Q (j,k))
    (h1 : ∀ j k, F (1,j,k)=b*Q (j,k)) :
    ∃ g : Option I, ∀ p, ¬good t g p → Q p=0 := by
  classical
  rcases hF with ⟨hdiag,hrow,hcol⟩
  have hD (i : I) : Q (.inl i,.inl i)=0 := by
    rcases hab with ha|hb
    · have H := hdiag i 0
      rw [h0] at H
      exact (mul_eq_zero.mp H).resolve_left ha
    · have H := hdiag i 1
      rw [h1] at H
      exact (mul_eq_zero.mp H).resolve_left hb
  have hL (i : I) (k : Axis I U) (h : a+t i*b ≠ 0) : Q (.inl i,k)=0 := by
    have H := hrow i k
    rw [h0,h1] at H
    have H' : (a+t i*b)*Q (.inl i,k)=0 := by linear_combination H
    exact (mul_eq_zero.mp H').resolve_left h
  have hR (j : Axis I U) (i : I) (h : a+t i*b ≠ 0) : Q (j,.inl i)=0 := by
    have H := hcol j i
    rw [h0,h1] at H
    have H' : (a+t i*b)*Q (j,.inl i)=0 := by linear_combination H
    exact (mul_eq_zero.mp H').resolve_left h
  have hgroup : ∃ g : Option I, ∀ i : I, ¬allowed (U:=U) t g (.inl i) →
      a+t i*b ≠ 0 := by
    by_cases he : ∃ i : I,a+t i*b=0
    · obtain ⟨j,hj⟩ := he
      have hb : b ≠ 0 := by
        intro he
        have ha : a=0 := by simpa [he] using hj
        exact hab.elim (fun h => h ha) (fun h => h he)
      refine ⟨some j,?_⟩
      intro i hallowed hi
      have H : (t i-t j)*b=0 := by linear_combination hi-hj
      have ht : t i=t j := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hb)
      exact hallowed ⟨j,rfl,ht⟩
    · refine ⟨none,?_⟩
      intro i _ hi
      exact he ⟨i,hi⟩
  obtain ⟨g,hg⟩ := hgroup
  refine ⟨g,?_⟩
  intro p hn
  by_contra hq
  apply hn
  refine ⟨?_,?_,?_⟩
  · rcases p with ⟨j,k⟩
    cases j with
    | inl i =>
      by_contra hh
      exact hq (hL i k (hg i hh))
    | inr j => trivial
  · rcases p with ⟨j,k⟩
    cases k with
    | inl i =>
      by_contra hh
      exact hq (hR j i (hg i hh))
    | inr k => trivial
  · intro i hi
    rw [hi] at hq
    exact hq (hD i)

/-- The same radial tuple eliminates every first-rank-one conormal,
even though its scalar coefficients and repeated-slope group are
chosen after the tuple. -/
theorem exists_no_rank_one [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ)
    (hcard : ∀ g : Option I,Nat.card (Support (U:=U) t g) ≤ Fintype.card R) :
    ∃ Y Z : R → Axis I U → ℂ,
      ∀ (F : Tensor I U) (a b : ℂ) (Q : Axis I U × Axis I U → ℂ),
        Conditions t F → (a ≠ 0 ∨ b ≠ 0) →
        (∀ j k,F (0,j,k)=a*Q (j,k)) →
        (∀ j k,F (1,j,k)=b*Q (j,k)) →
        (∀ r s,(∑ p : Axis I U × Axis I U,F (s,p.1,p.2)*Y r p.1*Z r p.2)=0) →
        Q=0 := by
  classical
  let S (g : Option I) := Support (U:=U) t g
  let : ∀ g : Option I,Fintype (S g) := fun g => Subtype.fintype (good t g)
  have hsize (g : Option I) : Fintype.card (S g) ≤ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard g
  obtain ⟨Y,Z,hdet⟩ := ScalarSupportDetector.simultaneous
    (R:=R) S (embed (U:=U) t) hsize
  refine ⟨Y,Z,?_⟩
  intro F a b Q hF hab h0 h1 hrad
  obtain ⟨g,hg⟩ := rank_one_support t F hF a b Q hab h0 h1
  have hradQ (r : R) :
      (∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
    rcases hab with ha|hb
    · have H := hrad r 0
      simp_rw [h0] at H
      have HH : a*(∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
        rw [Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro p _
        ring
      exact (mul_eq_zero.mp HH).resolve_left ha
    · have H := hrad r 1
      simp_rw [h1] at H
      have HH : b*(∑ p : Axis I U × Axis I U,Q p*Y r p.1*Z r p.2)=0 := by
        rw [Finset.mul_sum]
        convert H using 1
        apply Finset.sum_congr rfl
        intro p _
        ring
      exact (mul_eq_zero.mp HH).resolve_left hb
  have hres (r : R) :
      (∑ q : S g,Q q.val*Y r q.val.1*Z r q.val.2)=0 := by
    let f (p : Axis I U × Axis I U) := Q p*Y r p.1*Z r p.2
    have hsum := Fintype.sum_subtype_add_sum_subtype (good t g) f
    have hzero : (∑ q : {p : Axis I U × Axis I U // ¬good t g p},f q.val)=0 := by
      apply Finset.sum_eq_zero
      intro q _
      simp [f,hg q.val q.property]
    rw [hzero,add_zero] at hsum
    exact hsum.trans (hradQ r)
  have H := hdet g (fun q => Q q.val) hres
  funext p
  by_cases hp : good t g p
  · exact congrFun H ⟨p,hp⟩
  · exact hg p hp

#print axioms rank_one_support
#print axioms exists_no_rank_one

end ResearchVerification.Friedland.PairRankOneExclusion
