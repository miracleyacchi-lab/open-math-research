import ResearchVerification.Friedland.SquareH2.StructuredClosedBudget
import ResearchVerification.Friedland.SquareH2.PairLocalMinrank

/-! Apply the actual structured scalar gate to every contraction
of the literal normalized two-plane conormal. The partition is
exactly the equal-slope fibers of its given own directions.
Transport the same external pair variables by a coordinate
equivalence, and multiply with the previously verified sparse
first-rank-one exclusion polynomial. This does not presume that
contractions are nonzero or that their entries are independent. -/

namespace ResearchVerification.Friedland.SquareH2.PairStructuredMinrank

open MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

variable {I U R : Type}

abbrev Group (t : I → ℂ) := Set.range t
abbrev Fiber (t : I → ℂ) (s : Group t) := {i : I // t i=s.val}

instance groupFinite [Finite I] (t : I → ℂ) : Finite (Group t) :=
  Finite.of_surjective (fun i : I => (⟨t i,⟨i,rfl⟩⟩ : Group t))
    (by rintro ⟨s,⟨i,rfl⟩⟩; exact ⟨i,rfl⟩)

noncomputable instance groupFintype [Fintype I] (t : I → ℂ) :
    Fintype (Group t) := Fintype.ofFinite _

noncomputable def groupEquiv (t : I → ℂ) : (Σ s : Group t,Fiber t s) ≃ I :=
  Equiv.ofBijective (fun a => a.2.val) (by
    constructor
    · rintro ⟨s,i⟩ ⟨v,j⟩ h
      have hs : s=v := Subtype.ext (i.property.symm.trans
        ((congrArg t h).trans j.property))
      subst v
      have hj : i=j := Subtype.ext h
      subst j
      rfl
    · intro i
      exact ⟨⟨⟨t i,⟨i,rfl⟩⟩,⟨i,rfl⟩⟩,rfl⟩)

theorem groupEquiv_apply (t : I → ℂ) (a : Σ s : Group t,Fiber t s) :
    groupEquiv t a=a.2.val := rfl

noncomputable def axisEquiv (t : I → ℂ) :
    StructuredMinrankCover.Axis (Fiber t) U ≃ Axis I U :=
  (groupEquiv t).sumCongr (Equiv.refl U)

noncomputable def varsEquiv (t : I → ℂ) :
    (R × (StructuredMinrankCover.Axis (Fiber t) U ⊕
      StructuredMinrankCover.Axis (Fiber t) U)) ≃ Points I U R :=
  (Equiv.refl R).prodCongr ((axisEquiv t).sumCongr (axisEquiv t))

theorem fiber_bound [Fintype I] (t : I → ℂ) (G : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (s : Group t) : Fintype.card (Fiber t s) ≤ G := by
  classical
  obtain ⟨j,hj⟩ := s.property
  let f : Fiber t s → PairSupportCardinality.Group t (some j) :=
    fun i => ⟨i.val,⟨j,rfl,i.property.trans hj.symm⟩⟩
  have hf : Function.Injective f := by
    intro a b H
    apply Subtype.ext
    exact congrArg (fun q : PairSupportCardinality.Group t (some j) => q.val) H
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective f hf).trans (hG (some j))

/-- Pull back the exact scalar exclusion along the real marked
slope partition. This is a common polynomial in the original
radial coordinates, independent of the tested tensor. -/
theorem scalar_open [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G H : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hAxis : Nonempty (Axis I U))
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
      (G=1 → c=0) →
      x ≤ Fintype.card I-c → x ≤ Fintype.card U →
      y ≤ Fintype.card I-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
        G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ (F : Tensor I U) (a : Fin 2 → ℂ),Conditions t F → Radial v F →
          (contraction F a).rank ≤ H → contraction F a=0 := by
  classical
  let E := axisEquiv (U:=U) t
  have hE : Nonempty (StructuredMinrankCover.Axis (Fiber t) U) :=
    ⟨E.symm (Classical.choice hAxis)⟩
  have hk : Fintype.card (StructuredMinrankCover.Marked (Fiber t))=Fintype.card I :=
    Fintype.card_congr (groupEquiv t)
  obtain ⟨Q,hQ,hgood⟩ := StructuredMinrankCover.radial_open
    (T:=Fiber t) (U:=U) (H:=H) (R:=R) G (fiber_bound t G hG) hE (by
      simpa only [hk] using hb)
  let V := varsEquiv (U:=U) (R:=R) t
  have hP : rename V Q ≠ 0 := by
    intro hz
    apply hQ
    apply (rename_injective V V.injective)
    simpa only [map_zero] using hz
  refine ⟨rename V Q,hP,?_⟩
  intro v hv F a hF hrad hr
  rw [eval_rename] at hv
  let M := contraction F a
  let N := M.submatrix E E
  have hN : StructuredMinrankCover.carrier N := by
    constructor
    · rintro ⟨s,i⟩ ⟨s',j⟩ h
      change (∑ l,a l*F (l,.inl i.val,.inl j.val))=0
      apply MarkedBlockCharts.different_slope_zero t F hF a i.val j.val
      intro ht
      exact h (Subtype.ext (i.property.symm.trans (ht.trans j.property)))
    · rintro ⟨s,i⟩
      change (∑ l,a l*F (l,.inl i.val,.inl i.val))=0
      exact MarkedBlockCharts.marked_diagonal_zero t F hF a i.val
  have hNr : N.rank ≤ H := by
    rw [Matrix.rank_submatrix]
    exact hr
  have hradN (r : R) :
      (∑ i,∑ j,N i j*(v ∘ V) (r,.inl i)*(v ∘ V) (r,.inr j))=0 := by
    change (∑ i,∑ j,M (E i) (E j)*v (r,.inl (E i))*v (r,.inr (E j)))=0
    calc
      _ = ∑ i,∑ j : Axis I U,M (E i) j*v (r,.inl (E i))*v (r,.inr j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact E.sum_comp (fun j => M (E i) j*v (r,.inl (E i))*v (r,.inr j))
      _ = ∑ i : Axis I U,∑ j : Axis I U,M i j*v (r,.inl i)*v (r,.inr j) :=
        E.sum_comp (fun i => ∑ j : Axis I U,M i j*v (r,.inl i)*v (r,.inr j))
      _ = 0 := contraction_radial F v hrad a r
  have hz := hgood (v ∘ V) hv N hN hNr hradN
  ext i j
  have HH := congrFun (congrFun hz (E.symm i)) (E.symm j)
  change M (E (E.symm i)) (E (E.symm j))=0 at HH
  change M i j = (0 : ℂ)
  simpa only [Equiv.apply_symm_apply] using HH

/-- The structured and sparse gates together imply the full
nonzero-direction intrinsic minrank, including the zero
contraction case. This is the exact gate needed by the outgoing
group detector, not merely an ambient rank estimate. -/
theorem minrank_open [Fintype I] [Fintype U] [Fintype R]
    (t : I → ℂ) (G H : ℕ)
    (hG : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ G)
    (hAxis : Nonempty (Axis I U))
    (hs : (Fintype.card U+G)^2-G ≤ Fintype.card R)
    (hb : ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
      (G=1 → c=0) →
      x ≤ Fintype.card I-c → x ≤ Fintype.card U →
      y ≤ Fintype.card I-c → y ≤ Fintype.card U →
      z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
      StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
        G c x y z ≤ Fintype.card R) :
    ∃ P : MvPolynomial (Points I U R) ℂ,P ≠ 0 ∧
      ∀ v : Points I U R → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ a : Fin 2 → ℂ,a ≠ 0 → H < (contraction F a).rank := by
  have hsparse (g : Option I) :
      Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card R := by
    rw [PairSupportCardinality.support_card]
    exact ((PairSupportCardinality.support_size_monotone
      (Fintype.card U)) (hG g)).trans hs
  obtain ⟨A,hA,ha⟩ := scalar_open (R:=R) t G H hG hAxis hb
  obtain ⟨B,hB,hb⟩ := rank_one_open (R:=R) t hsparse
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hr hn a hdir
  rw [map_mul] at hv
  by_contra! h
  have hz := ha v (left_ne_zero_of_mul hv) F a hF hr h
  exact hn (hb v (right_ne_zero_of_mul hv) F hF hr a hdir hz)

#print axioms fiber_bound
#print axioms scalar_open
#print axioms minrank_open

end ResearchVerification.Friedland.SquareH2.PairStructuredMinrank
