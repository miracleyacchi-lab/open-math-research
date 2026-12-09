import ResearchVerification.Friedland.RationalIncidence

/-! Scalar radial incidence by explicit elimination of a coordinate of
each actual long-factor pair. For a polynomial family with d parameters,
the bad tuples of r pairs have a finite rational cover using
d + r*(m+n-1) parameters. A nonzero specialized matrix always supplies
a pivot on one side or the other. Projective rank-stratum families
must still be constructed separately. -/

namespace ResearchVerification.Friedland.ScalarRadialIncidence

open MvPolynomial RationalIncidence
open scoped BigOperators

variable {P J C R : Type}

abbrev W (J C : Type) := J ⊕ C
abbrev Pattern (J C R : Type) := C × (R → W J C)
abbrev Free (p : Pattern J C R) := Σ r : R, {v : W J C // v ≠ p.2 r}
abbrev Param (P : Type) (p : Pattern J C R) := P ⊕ Free p

noncomputable def freeVar (p : Pattern J C R) (r : R) (v : W J C) :
    MvPolynomial (Param P p) ℂ := by
  classical
  exact if h : v ≠ p.2 r then X (.inr ⟨r, ⟨v,h⟩⟩) else 0

noncomputable def liftM (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (i : J) (j : C) : MvPolynomial (Param P p) ℂ :=
  rename Sum.inl (M i j)

noncomputable def denominator [Fintype J] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ :=
  match p.2 r with
  | .inl i => liftM M p i p.1
  | .inr j => ∑ i, liftM M p i j * freeVar p r (.inl i)

noncomputable def numerator [Fintype J] [Fintype C] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ :=
  match p.2 r with
  | .inl _ => -∑ i, liftM M p i p.1 * freeVar p r (.inl i)
  | .inr _ => -∑ i, ∑ j, liftM M p i j * freeVar p r (.inl i) * freeVar p r (.inr j)

noncomputable def totalDen [Fintype J] [Fintype R] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) : MvPolynomial (Param P p) ℂ :=
  ∏ r, denominator M p r

noncomputable def otherDen [Fintype J] [Fintype R] (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (r : R) : MvPolynomial (Param P p) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r, denominator M p s

theorem specialize_poly {I : Type} (D A : MvPolynomial I ℂ)
    (x : I → ℂ) (h : eval x D ≠ 0) :
    specialize D x h (algebraMap (MvPolynomial I ℂ) (Localization.Away D) A) = eval x A := by
  simp [specialize]

/-- The missing coordinate uses the actual product of pivot denominators. -/
noncomputable def chart [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (p : Pattern J C R) (v : R × W J C) : Localization.Away (totalDen M p) := by
  classical
  exact if v.2 = p.2 v.1 then
    algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (numerator M p v.1) *
      algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (otherDen M p v.1) *
        IsLocalization.Away.invSelf (totalDen M p)
  else algebraMap (MvPolynomial (Param P p) ℂ) (Localization.Away (totalDen M p)) (freeVar p v.1 v.2)

def pack (p : Pattern J C R) (x : P → ℂ) (v : R × W J C → ℂ) : Param P p → ℂ
  | .inl i => x i
  | .inr q => v (q.1,q.2.val)

open scoped Classical in
theorem eval_free (p : Pattern J C R) (x : P → ℂ) (v : R × W J C → ℂ)
    (r : R) (w : W J C) :
    eval (pack p x v) (freeVar p r w) = if w = p.2 r then 0 else v (r,w) := by
  by_cases h : w = p.2 r <;> simp [freeVar, h, pack]

theorem eval_lift (M : J → C → MvPolynomial P ℂ) (p : Pattern J C R)
    (x : P → ℂ) (v : R × W J C → ℂ) (i : J) (j : C) :
    eval (pack p x v) (liftM M p i j) = eval x (M i j) := by
  rw [liftM, eval_rename]
  congr 1

/-- Recover the original tuple exactly on the chart's domain. -/
theorem chart_recovers [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ) (p : Pattern J C R)
    (x : P → ℂ) (v : R × W J C → ℂ)
    (hden : ∀ r, eval (pack p x v) (denominator M p r) ≠ 0)
    (hsolve : ∀ r, v (r,p.2 r) * eval (pack p x v) (denominator M p r) =
      eval (pack p x v) (numerator M p r)) :
    ∃ h : eval (pack p x v) (totalDen M p) ≠ 0,
      (fun q => specialize (totalDen M p) (pack p x v) h (chart M p q)) = v := by
  classical
  have hD : eval (pack p x v) (totalDen M p) ≠ 0 := by
    rw [totalDen,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  funext q
  rcases q with ⟨r,w⟩
  by_cases h : w = p.2 r
  · subst w
    have hproduct : otherDen M p r * denominator M p r = totalDen M p := by
      unfold otherDen totalDen
      exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
    have hprod := congrArg (eval (pack p x v)) hproduct
    rw [map_mul] at hprod
    have hi := congrArg (specialize (totalDen M p) (pack p x v) hD)
      (IsLocalization.Away.mul_invSelf (S := Localization.Away (totalDen M p)) (totalDen M p))
    rw [map_mul,specialize_poly,map_one] at hi
    simp only [chart,if_true,map_mul,specialize_poly]
    rw [← hsolve r]
    calc
      _ = v (r,p.2 r) * (eval (pack p x v) (totalDen M p) *
          specialize (totalDen M p) (pack p x v) hD
            (IsLocalization.Away.invSelf (totalDen M p))) := by
        rw [← hprod]
        ring
      _ = _ := by rw [hi,mul_one]
  · simp [chart,h,specialize_poly,eval_free]

open scoped Classical in
theorem card_param [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (p : Pattern J C R) :
    Fintype.card (Param P p) = Fintype.card P +
      Fintype.card R*(Fintype.card (W J C)-1) := by
  have h (r : R) : Fintype.card {v : W J C // v ≠ p.2 r} =
      Fintype.card (W J C)-1 := by
    rw [Fintype.card_subtype_compl (fun v : W J C => v = p.2 r),Fintype.card_subtype_eq]
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp [h]

open scoped Classical in
theorem erase_equation {I : Type} [Fintype I]
    (a b : I → ℂ) (i : I) (h : ∑ k,a k*b k = 0) :
    b i*a i = -∑ k,a k*(if k=i then 0 else b k) := by
  have hsplit : (∑ k,a k*b k) =
      a i*b i + ∑ k,a k*(if k=i then 0 else b k) := by
    have hsingle : (∑ k : I, if k=i then a i*b i else 0) = a i*b i := by simp
    rw [← hsingle,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=i
    · subst k
      simp
    · simp [hk]
  rw [h] at hsplit
  linear_combination -hsplit

/-- A nonzero contraction supplies a z pivot; if all contractions
are zero, a fixed nonzero matrix entry supplies a y pivot. -/
theorem covers_bad [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (x : P → ℂ) (v : R × W J C → ℂ)
    (hM : ∃ i j,eval x (M i j) ≠ 0)
    (hbad : ∀ r, (∑ i,∑ j,eval x (M i j)*v (r,.inl i)*v (r,.inr j))=0) :
    ∃ p : Pattern J C R,
      ∃ h : eval (pack p x v) (totalDen M p) ≠ 0,
        (fun q => specialize (totalDen M p) (pack p x v) h (chart M p q))=v := by
  classical
  obtain ⟨i₀,j₀,h₀⟩ := hM
  let A (r : R) (j : C) := ∑ i,eval x (M i j)*v (r,.inl i)
  let miss (r : R) : W J C :=
    if h : ∃ j,A r j ≠ 0 then .inr (Classical.choose h) else .inl i₀
  let p : Pattern J C R := (j₀,miss)
  have hcase (r : R) :
      (eval (pack p x v) (denominator M p r) ≠ 0) ∧
      (v (r,p.2 r)*eval (pack p x v) (denominator M p r)=
        eval (pack p x v) (numerator M p r)) := by
    by_cases h : ∃ j,A r j ≠ 0
    · let j := Classical.choose h
      have hj : A r j ≠ 0 := Classical.choose_spec h
      have hm : p.2 r = .inr j := by simp [p,miss,h,j]
      have hsum : (∑ k,A r k*v (r,.inr k))=0 := by
        have H := hbad r
        rw [Finset.sum_comm] at H
        simpa only [A,Finset.sum_mul] using H
      have he := erase_equation (A r) (fun k => v (r,.inr k)) j hsum
      have hden : eval (pack p x v) (denominator M p r)=A r j := by
        simp [denominator,hm,map_sum,map_mul,eval_lift,eval_free,A]
      have hnum : eval (pack p x v) (numerator M p r) =
          -∑ k,A r k*(if k=j then 0 else v (r,.inr k)) := by
        simp only [numerator,hm,map_neg,map_sum,map_mul,eval_lift,eval_free]
        simp only [Sum.inl_ne_inr,if_false,Sum.inr.injEq]
        congr 1
        rw [Finset.sum_comm]
        simp only [A,Finset.sum_mul]
      rw [hden,hnum,hm]
      exact ⟨hj,he⟩
    · have hm : p.2 r = .inl i₀ := by simp [p,miss,h]
      have hz : A r j₀=0 := by
        by_contra hn
        exact h ⟨j₀,hn⟩
      have he := erase_equation (fun i => eval x (M i j₀))
        (fun i => v (r,.inl i)) i₀ hz
      have hp1 : p.1=j₀ := rfl
      have hden : eval (pack p x v) (denominator M p r)=eval x (M i₀ j₀) := by
        simp only [denominator,hm,eval_lift,hp1]
      have hnum : eval (pack p x v) (numerator M p r) =
          -∑ i,eval x (M i j₀)*(if i=i₀ then 0 else v (r,.inl i)) := by
        simp only [numerator,hm,map_neg,map_sum,map_mul,eval_lift,eval_free,Sum.inl.injEq,hp1]
      rw [hden,hnum,hm]
      exact ⟨h₀,he⟩
  obtain ⟨hh,hv⟩ := chart_recovers M p x v (fun r => (hcase r).1) (fun r => (hcase r).2)
  exact ⟨p,hh,hv⟩

/-- A single nonzero polynomial vanishes on every actual bad pair
tuple of the entire polynomial matrix family. -/
theorem radial_relation [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (hJ : Nonempty J) (hd : Fintype.card P < Fintype.card R) :
    ∃ Q : MvPolynomial (R × W J C) ℂ, Q ≠ 0 ∧
      ∀ (x : P → ℂ) (v : R × W J C → ℂ),
        (∃ i j,eval x (M i j) ≠ 0) →
        (∀ r,(∑ i,∑ j,eval x (M i j)*v (r,.inl i)*v (r,.inr j))=0) →
        eval v Q=0 := by
  classical
  let K := {p : Pattern J C R // totalDen M p ≠ 0}
  let : Fintype K := Fintype.ofFinite _
  let I (p : K) := Param P p.val
  let : ∀ k,Fintype (I k) := fun k => inferInstanceAs (Fintype (Param P k.val))
  let D (p : K) := totalDen M p.val
  let F (p : K) := chart M p.val
  have hcard (p : K) : Fintype.card (I p) < Fintype.card (R × W J C) := by
    change Fintype.card (Param P p.val) < Fintype.card (R × W J C)
    rw [card_param,Fintype.card_prod]
    have hW : 0 < Fintype.card (W J C) := by
      apply Fintype.card_pos_iff.mpr
      obtain ⟨j⟩ := hJ
      exact ⟨.inl j⟩
    have hw : Fintype.card (W J C)=Fintype.card (W J C)-1+1 := by omega
    have HH : Fintype.card R*Fintype.card (W J C)=
        Fintype.card R*(Fintype.card (W J C)-1)+Fintype.card R := by
      conv_lhs => rw [hw]
      ring
    rw [HH]
    omega
  obtain ⟨Q,hQ,hzero⟩ := finite_chart_relation I D (fun k => k.property) F hcard
  refine ⟨Q,hQ,?_⟩
  intro x v hM hbad
  obtain ⟨p,hp,he⟩ := covers_bad M x v hM hbad
  have hP : totalDen M p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact hp rfl
  have H := hzero ⟨p,hP⟩ (pack p x v) hp
  exact (congrArg (fun v => eval v Q) he.symm).trans H

theorem exists_radial_exclusion [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (M : J → C → MvPolynomial P ℂ)
    (hJ : Nonempty J) (hd : Fintype.card P < Fintype.card R) :
    ∃ Y : R → J → ℂ, ∃ Z : R → C → ℂ,
      ∀ x : P → ℂ, (∃ i j,eval x (M i j) ≠ 0) →
        ∃ r, (∑ i,∑ j,eval x (M i j)*Y r i*Z r j) ≠ 0 := by
  obtain ⟨Q,hQ,hzero⟩ := radial_relation M hJ hd
  have hex : ∃ v : R × W J C → ℂ,eval v Q ≠ 0 := by
    by_contra! h
    apply hQ
    apply MvPolynomial.funext
    intro v
    rw [h v,map_zero]
  obtain ⟨v,hv⟩ := hex
  refine ⟨fun r i => v (r,.inl i),fun r j => v (r,.inr j),?_⟩
  intro x hx
  by_contra! hbad
  exact hv (hzero x v hx hbad)

#print axioms chart_recovers
#print axioms covers_bad
#print axioms exists_radial_exclusion

end ResearchVerification.Friedland.ScalarRadialIncidence
