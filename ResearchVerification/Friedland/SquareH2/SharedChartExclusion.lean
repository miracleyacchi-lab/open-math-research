import ResearchVerification.Friedland.ScalarRadialIncidence

/-! Shared-parameter finite rational covers for disjoint groups.
This generalizes the already checked MultiRadialIncidence argument.
Each local chart has a common original parameter summand P and its
own private variables. We do not take independent copies of P.
Local codimension bounds therefore add before the single strict
transcendence-degree comparison. -/

namespace ResearchVerification.Friedland.SquareH2.SharedChartExclusion

open MvPolynomial RationalIncidence
open scoped BigOperators

structure Chart (U Q : Type) where
  den : MvPolynomial U ℂ
  num : Q → MvPolynomial U ℂ

def Recovers {U Q : Type} (F : Chart U Q) (x : U → ℂ) (v : Q → ℂ) : Prop :=
  eval x F.den ≠ 0 ∧ ∀ a,eval x (F.num a)=eval x F.den*v a

variable {P R : Type} {W Q : R → Type} {Free : ∀ r,W r → Type}

abbrev Params (P : Type) (Free : ∀ r,W r → Type) (w : ∀ r,W r) :=
  P ⊕ (Σ r,Free r (w r))

def lift (w : ∀ r,W r) (r : R) :
    P ⊕ Free r (w r) → Params P Free w :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

def pack (w : ∀ r,W r) (x : P → ℂ) (u : ∀ r,Free r (w r) → ℂ) :
    Params P Free w → ℂ :=
  Sum.elim x (fun a => u a.1 a.2)

noncomputable def denAt (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) : MvPolynomial (Params P Free w) ℂ :=
  rename (lift w r) (F r (w r)).den

noncomputable def numAt (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) (a : Q r) : MvPolynomial (Params P Free w) ℂ :=
  rename (lift w r) ((F r (w r)).num a)

noncomputable def den [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r)) (w : ∀ r,W r) :
    MvPolynomial (Params P Free w) ℂ :=
  ∏ r,denAt F w r

noncomputable def otherDen [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (r : R) : MvPolynomial (Params P Free w) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase r,denAt F w s

noncomputable def output [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (a : Σ r,Q r) : Localization.Away (den F w) :=
  algebraMap (MvPolynomial (Params P Free w) ℂ) (Localization.Away (den F w))
    (numAt F w a.1 a.2*otherDen F w a.1)*
      IsLocalization.Away.invSelf (den F w)

/-- The actual original parameter value is identical in all local
recoveries. The product denominator is nonzero at the assembled
point and recovers the actual full tuple. -/
theorem recover [Fintype R]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (w : ∀ r,W r) (x : P → ℂ) (u : ∀ r,Free r (w r) → ℂ)
    (v : ∀ r,Q r → ℂ)
    (hr : ∀ r,Recovers (F r (w r)) (Sum.elim x (u r)) (v r)) :
    ∃ h : eval (pack w x u) (den F w) ≠ 0,
      ∀ a : Σ r,Q r,
        specialize (den F w) (pack w x u) h (output F w a)=v a.1 a.2 := by
  classical
  let t := pack w x u
  let D := den F w
  have hlift (r : R) : t ∘ lift w r=Sum.elim x (u r) := by
    funext a
    cases a <;> rfl
  have hden (r : R) : eval t (denAt F w r) ≠ 0 := by
    simpa only [denAt,eval_rename,hlift] using (hr r).1
  have hnum (r : R) (a : Q r) : eval t (numAt F w r a)=
      eval t (denAt F w r)*v r a := by
    simpa only [numAt,denAt,eval_rename,hlift] using (hr r).2 a
  have hD : eval t D ≠ 0 := by
    change eval t (den F w) ≠ 0
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun r _ => hden r)
  refine ⟨hD,?_⟩
  rintro ⟨r,a⟩
  have hp : otherDen F w r*denAt F w r=D := by
    change otherDen F w r*denAt F w r=den F w
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
  have he := congrArg (eval t) hp
  rw [map_mul] at he
  have hi := congrArg (specialize D t hD)
    (IsLocalization.Away.mul_invSelf (S:=Localization.Away D) D)
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_one] at hi
  change specialize D t hD
    (algebraMap (MvPolynomial (Params P Free w) ℂ) (Localization.Away D)
      (numAt F w r a*otherDen F w r)*IsLocalization.Away.invSelf D)=_
  rw [map_mul,ScalarRadialIncidence.specialize_poly,map_mul,hnum]
  calc
    _ = v r a*((eval t (otherDen F w r)*eval t (denAt F w r))*
          specialize D t hD (IsLocalization.Away.invSelf D)) := by ring
    _ = _ := by rw [he,hi,mul_one]

theorem card_params [Fintype P] [Fintype R] [∀ r (w : W r),Fintype (Free r w)]
    (w : ∀ r,W r) :
    Fintype.card (Params P Free w)=Fintype.card P+∑ r,Fintype.card (Free r (w r)) := by
  rw [Fintype.card_sum,Fintype.card_sigma]

/-- Generic exclusion for a union of local rational covers whose
private codimensions add. In particular the shared P dimension can
exceed the codimension of any ONE group. Only the total strict
deficit is required. The private chart counts need hold only for
the actual chosen patterns, not all syntactically possible pivots. -/
theorem exclusion [Fintype P] [Fintype R] [∀ r,Fintype (Q r)]
    [∀ r,Finite (W r)] [∀ r (w : W r),Fintype (Free r w)]
    (F : ∀ r (w : W r),Chart (P ⊕ Free r w) (Q r))
    (cost : R → ℕ) (hb : Fintype.card P < ∑ r,cost r) :
    ∃ H : MvPolynomial (Σ r,Q r) ℂ,H ≠ 0 ∧
      ∀ (x : P → ℂ) (v : ∀ r,Q r → ℂ),
        (∀ r,∃ (w : W r) (u : Free r w → ℂ),
          Fintype.card (Free r w)+cost r ≤ Fintype.card (Q r) ∧
            Recovers (F r w) (Sum.elim x u) (v r)) →
        eval (fun a : Σ r,Q r => v a.1 a.2) H=0 := by
  classical
  let K := {w : ∀ r,W r // den F w ≠ 0 ∧
    Fintype.card (Params P Free w) < Fintype.card (Σ r,Q r)}
  let : Fintype K := Fintype.ofFinite _
  let U (w : K) := Params P Free w.val
  let : ∀ w : K,Fintype (U w) := fun w =>
    inferInstanceAs (Fintype (Params P Free w.val))
  obtain ⟨H,hH,hzero⟩ := finite_chart_relation U
    (fun w => den F w.val) (fun w => w.property.1)
    (fun w => output F w.val) (fun w => w.property.2)
  refine ⟨H,hH,?_⟩
  intro x v hv
  choose w u hcard hr using hv
  obtain ⟨hD,hrec⟩ := recover F w x u v hr
  have hd : den F w ≠ 0 := by
    intro hz
    apply hD
    rw [hz,map_zero]
  have hc : Fintype.card (Params P Free w) < Fintype.card (Σ r,Q r) := by
    rw [card_params,Fintype.card_sigma]
    have H : (∑ r,(Fintype.card (Free r (w r))+cost r)) ≤
        ∑ r,Fintype.card (Q r) := Finset.sum_le_sum (fun r _ => hcard r)
    rw [Finset.sum_add_distrib] at H
    omega
  let k : K := ⟨w,hd,hc⟩
  have he := hzero k (pack w x u) hD
  change eval (fun a => specialize (den F w) (pack w x u) hD
    (output F w a)) H=0 at he
  have hv' : (fun a : Σ r,Q r => specialize (den F w) (pack w x u) hD
    (output F w a))=fun a => v a.1 a.2 := funext hrec
  rwa [hv'] at he

#print axioms recover
#print axioms card_params
#print axioms exclusion

end ResearchVerification.Friedland.SquareH2.SharedChartExclusion
