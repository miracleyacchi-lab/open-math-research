import ResearchVerification.Friedland.MultiRadialFiniteCover
import ResearchVerification.Friedland.RationalIncidence

/-! Simultaneous radial incidence on the intrinsic minrank stratum.
Each factor pair has its own finite pivot choice and free variables,
but the polynomial-family variables P are shared across ALL pairs.
The cover therefore has N+E*(m+n-d) parameters, not E*N.
A single nonzero polynomial excludes the entire covered locus
whenever N<d*E. This is the multi-equation incidence component
of the square H2 proof, not the whole grouped detector theorem. -/

namespace ResearchVerification.Friedland.MultiRadialIncidence

open MvPolynomial RationalIncidence MultiRadialPairCharts
open scoped BigOperators

variable {P J C R : Type} {d : ℕ}

abbrev Patterns (R J C : Type) (d : ℕ) :=
  R → MultiRadialFiniteCover.Pattern J C d

abbrev Params (P : Type) (p : Patterns R J C d) :=
  P ⊕ (Σ r : R,MultiRadialFiniteCover.Free (p r))

def lift (p : Patterns R J C d) (r : R) :
    P ⊕ MultiRadialFiniteCover.Free (p r) → Params P p :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

noncomputable def denAt [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) :
    MvPolynomial (Params P p) ℂ :=
  rename (lift p r) (MultiRadialFiniteCover.chart F (p r)).den

noncomputable def numAt [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) (w : J ⊕ C) :
    MvPolynomial (Params P p) ℂ :=
  rename (lift p r) ((MultiRadialFiniteCover.chart F (p r)).num w)

noncomputable def den [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) :
    MvPolynomial (Params P p) ℂ :=
  ∏ r,denAt F p r

noncomputable def otherDen [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (r : R) :
    MvPolynomial (Params P p) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r,denAt F p s

noncomputable def output [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (q : R × (J ⊕ C)) :
    Localization.Away (den F p) :=
  algebraMap (MvPolynomial (Params P p) ℂ) (Localization.Away (den F p))
    (numAt F p q.1 q.2*otherDen F p q.1)*
      IsLocalization.Away.invSelf (den F p)

def pack (p : Patterns R J C d) (x : P → ℂ)
    (v : ∀ r,MultiRadialFiniteCover.Free (p r) → ℂ) :
    Params P p → ℂ :=
  Sum.elim x (fun q => v q.1 q.2)

theorem recover [Fintype R] [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Patterns R J C d) (x : P → ℂ)
    (v : ∀ r,MultiRadialFiniteCover.Free (p r) → ℂ)
    (Y : R → J → ℂ) (Z : R → C → ℂ)
    (hr : ∀ r,Recovers (MultiRadialFiniteCover.chart F (p r))
      (Sum.elim x (v r)) (Y r) (Z r)) :
    ∃ h : eval (pack p x v) (den F p) ≠ 0,
      ∀ q : R × (J ⊕ C),
        specialize (den F p) (pack p x v) h (output F p q)=
          Sum.elim (Y q.1) (Z q.1) q.2 := by
  classical
  let u := pack p x v
  let D := den F p
  have hlift (r : R) : u ∘ lift p r=Sum.elim x (v r) := by
    funext a
    cases a <;> rfl
  have hden (r : R) : eval u (denAt F p r) ≠ 0 := by
    simpa only [denAt,eval_rename,hlift] using (hr r).1
  have hnum (r : R) (a : J ⊕ C) :
      eval u (numAt F p r a)=
        eval u (denAt F p r)*Sum.elim (Y r) (Z r) a := by
    simpa only [numAt,denAt,eval_rename,hlift] using (hr r).2 a
  have hD : eval u D ≠ 0 := by
    change eval u (den F p) ≠ 0
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  rintro ⟨r,a⟩
  have hp : otherDen F p r*denAt F p r=D := by
    change otherDen F p r*denAt F p r=den F p
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
  have he := congrArg (eval u) hp
  rw [map_mul] at he
  have hi := congrArg (specialize D u hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at hi
  change specialize D u hD
    (algebraMap (MvPolynomial (Params P p) ℂ) (Localization.Away D)
      (numAt F p r a*otherDen F p r)*IsLocalization.Away.invSelf D)=_
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_mul,hnum]
  calc
    _ = Sum.elim (Y r) (Z r) a*
        ((eval u (otherDen F p r)*eval u (denAt F p r))*
          specialize D u hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [he,hi,mul_one]

open scoped Classical in
theorem card_params [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (p : Patterns R J C d) (hJ : d ≤ Fintype.card J)
    (hC : d ≤ Fintype.card C) :
    Fintype.card (Params P p)=Fintype.card P+
      Fintype.card R*(Fintype.card J+Fintype.card C-d) := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp [MultiRadialFiniteCover.free_card,hJ,hC]

/-- Exact multiradial incidence exclusion with the original
parameters chosen AFTER the common open factor tuple. The minrank
condition is intrinsic to the evaluated family, not a condition on
the excluded tuple of pairs. -/
theorem multi_radial_relation [Fintype P] [Fintype J] [Fintype C] [Fintype R]
    (F : Family P J C d) (hJ : d ≤ Fintype.card J)
    (hC : d ≤ Fintype.card C)
    (hd : Fintype.card P<Fintype.card R*d) :
    ∃ Q : MvPolynomial (R × (J ⊕ C)) ℂ,Q ≠ 0 ∧
      ∀ (x : P → ℂ) (v : R × (J ⊕ C) → ℂ),
        MultiRadialSelection.Minrank (evalFamily F x) →
        (∀ r,(MultiRadialSelection.rows (evalFamily F x)
          (fun a => v (r,.inl a))).mulVec (fun b => v (r,.inr b))=0) →
        eval v Q=0 := by
  classical
  let K := {p : Patterns R J C d // den F p ≠ 0}
  let : Fintype K := Fintype.ofFinite _
  let I (p : K) := Params P p.val
  let : ∀ p : K,Fintype (I p) := fun p =>
    inferInstanceAs (Fintype (Params P p.val))
  have hcard (p : K) : Fintype.card (I p)<Fintype.card (R × (J ⊕ C)) := by
    change Fintype.card (Params P p.val)<Fintype.card (R × (J ⊕ C))
    rw [card_params p.val hJ hC,Fintype.card_prod,Fintype.card_sum]
    have h : Fintype.card R*(Fintype.card J+Fintype.card C)=
        Fintype.card R*(Fintype.card J+Fintype.card C-d)+Fintype.card R*d := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨Q,hQ,hzero⟩ := finite_chart_relation I
    (fun p => den F p.val) (fun p => p.property)
    (fun p => output F p.val) hcard
  refine ⟨Q,hQ,?_⟩
  intro x v hmin hz
  choose p w hw using fun r : R => MultiRadialFiniteCover.covers
    F x hmin (fun a => v (r,.inl a)) (fun b => v (r,.inr b)) (hz r)
  obtain ⟨hD,H⟩ := recover F p x w
    (fun r a => v (r,.inl a)) (fun r b => v (r,.inr b)) hw
  have hpoly : den F p ≠ 0 := by
    intro h
    apply hD
    rw [h,map_zero]
  let k : K := ⟨p,hpoly⟩
  have hfun : (fun q => specialize (den F p) (pack p x w) hD
      (output F p q))=v := by
    funext q
    rcases q with ⟨r,a|b⟩
    · exact H (r,.inl a)
    · exact H (r,.inr b)
  have Hzero := hzero k (pack p x w) hD
  change eval (fun q => specialize (den F p) (pack p x w) hD (output F p q)) Q=0 at Hzero
  rwa [hfun] at Hzero

#print axioms recover
#print axioms card_params
#print axioms multi_radial_relation

end ResearchVerification.Friedland.MultiRadialIncidence
