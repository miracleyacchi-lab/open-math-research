import ResearchVerification.Friedland.SquareH2.GroupChartComposition

/-! Select the finite layout required by the composed group chart
from the actual long factors, including the failed-label count.
This is not a generic independence assumption on the list Ay_i. -/

namespace ResearchVerification.Friedland.SquareH2.GroupLayoutSelection

open GroupBasisSelection GroupChartComposition Matrix
open scoped BigOperators

variable {L I J : Type} [Fintype L] [Fintype J]

noncomputable def failed (A B : Matrix I J ℂ) (y : L → J → ℂ) : Finset L := by
  classical
  exact Finset.univ.filter (fun l => B.mulVec (y l) ∈
    Submodule.span ℂ (Set.range (fun t : L => A.mulVec (y t))))

theorem mem_failed (A B : Matrix I J ℂ) (y : L → J → ℂ) (l : L) :
    l ∈ failed A B y ↔ B.mulVec (y l) ∈
      Submodule.span ℂ (Set.range (fun t : L => A.mulVec (y t))) := by
  classical
  simp [failed]

structure Witness (A B : Matrix I J ℂ) (y : L → J → ℂ) where
  h : ℕ
  q : ℕ
  layout : Layout L h q
  a : Fin q × Fin h → ℂ
  b : ∀ t : Others layout.basis,Coeff layout t → ℂ
  hBound : h ≤ Fintype.card L
  qBound : q ≤ h
  qFailed : q ≤ layout.failed.card
  outsideFailed : Nat.card {t : Others layout.basis // t.val ∈ layout.failed}
    = layout.failed.card-q
  indep : LinearIndependent ℂ (fun k : Fin h => A.mulVec (y (layout.basis k)))
  relation : ∀ k : Fin q,B.mulVec (y (layout.basis (layout.failedBasis k)))=
    fun i => ∑ t : Fin h,a (k,t)*A.mulVec (y (layout.basis t)) i
  nonbasis : ∀ r : Others layout.basis,A.mulVec (y r.val)=
    fun i => ∑ k,b r k*A.mulVec (y (layout.basis (basisAt layout r k))) i
  good : ∀ r,r ∉ layout.failed → B.mulVec (y r) ∉
    Submodule.span ℂ (Set.range (fun k : Fin h => A.mulVec (y (layout.basis k))))

/-- Every actual pair of slice maps has a suitable finite layout.
All coefficients are actual linear representations, not independent
vectors that are later asserted to be compatible. -/
theorem exists_witness (A B : Matrix I J ℂ) (y : L → J → ℂ) :
    Nonempty (Witness A B y) := by
  classical
  let v (l : L) := A.mulVec (y l)
  let S := failed A B y
  obtain ⟨s⟩ := exists_selected v S
  let h := s.large.card
  let q := s.small.card
  let l : Layout L h q :=
    ⟨labels s.large,smallToLarge v S s,S⟩
  let w : Fin h → I → ℂ := fun k => v (l.basis k)
  have hw : Set.range w=v '' (s.large : Set L) := by
    change Set.range (v ∘ labels s.large)=_
    rw [Set.range_comp,labels_range]
  have hspan : Submodule.span ℂ (Set.range w)=
      Submodule.span ℂ (Set.range v) := by
    rw [hw]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨t,_,rfl⟩
      exact Set.mem_range_self t
    · exact Submodule.span_le.mpr s.large_span
  have hi : LinearIndependent ℂ w := by
    have H : LinearIndependent ℂ (fun t : s.large => v t.val) := s.large_indep
    exact H.comp (labelEquiv s.large) (labelEquiv s.large).injective
  have hrel (k : Fin q) :
      ∃ a : Fin h → ℂ,B.mulVec (y (l.basis (l.failedBasis k)))=
        fun i => ∑ t : Fin h,a t*w t i := by
    have hlabel : l.basis (l.failedBasis k)=labels s.small k :=
      smallToLarge_apply v S s k
    have hm : l.basis (l.failedBasis k) ∈ S := by
      rw [hlabel]
      exact s.small_subset (labelEquiv s.small k).property
    have hmem : B.mulVec (y (l.basis (l.failedBasis k))) ∈
        Submodule.span ℂ (Set.range w) := by
      rw [hspan]
      exact (mem_failed A B y _).mp hm
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hmem
    refine ⟨a,?_⟩
    funext i
    simpa using (congrFun ha i).symm
  choose a ha using hrel
  have hn (r : Others l.basis) :
      ∃ b : Coeff l r → ℂ,v r.val=fun i =>
        ∑ k,b k*w (basisAt l r k) i := by
    let wr : Coeff l r → I → ℂ := fun k => w (basisAt l r k)
    have hmem : v r.val ∈ Submodule.span ℂ (Set.range wr) := by
      by_cases hr : r.val ∈ S
      · have hsub : v '' (s.small : Set L) ⊆ Set.range wr := by
          rintro _ ⟨t,ht,rfl⟩
          have ht' : t ∈ Set.range (labels s.small) := by
            rw [labels_range]
            exact ht
          obtain ⟨k,hk⟩ := ht'
          let k' : Coeff l r := Fin.cast
            (by change q=coeffCount l r; simp [coeffCount,l,hr]) k
          refine ⟨k',?_⟩
          have hb : basisAt l r k'=l.failedBasis k := by
            simp [basisAt,coeffCount,l,hr,k']
            apply Fin.ext
            rfl
          change v (l.basis (basisAt l r k'))=v t
          rw [hb,show l.basis (l.failedBasis k)=labels s.small k from
            smallToLarge_apply v S s k,hk]
        exact (Submodule.span_mono hsub) (s.small_span ⟨r.val,hr,rfl⟩)
      · have hsub : v '' (s.large : Set L) ⊆ Set.range wr := by
          rintro _ ⟨t,ht,rfl⟩
          have ht' : t ∈ Set.range (labels s.large) := by
            rw [labels_range]
            exact ht
          obtain ⟨k,hk⟩ := ht'
          let k' : Coeff l r := Fin.cast
            (by change h=coeffCount l r; simp [coeffCount,l,hr]) k
          refine ⟨k',?_⟩
          have hb : basisAt l r k'=k := by
            simp [basisAt,coeffCount,l,hr,k']
            apply Fin.ext
            rfl
          change v (l.basis (basisAt l r k'))=v t
          rw [hb]
          exact congrArg v hk
        exact (Submodule.span_mono hsub) (s.large_span (Set.mem_range_self r.val))
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℂ)).mp hmem
    refine ⟨b,?_⟩
    funext i
    simpa [wr] using (congrFun hb i).symm
  choose b hb using hn
  have houtside (t : L) : t ∉ Set.range l.basis ↔ t ∉ s.large := by
    change t ∉ Set.range (labels s.large) ↔ _
    rw [labels_range]
    rfl
  let F := {r : Others l.basis // r.val ∈ l.failed}
  let e : F ≃ (S \ s.small : Finset L) := {
    toFun := fun r => ⟨r.val.val,Finset.mem_sdiff.mpr
      ⟨r.property,fun H => (houtside r.val.val).mp r.val.property (s.nested H)⟩⟩
    invFun := fun r => ⟨⟨r.val,(houtside r.val).mpr (fun H =>
      (Finset.mem_sdiff.mp r.property).2
        ((s.exact_failed r.val H).mp (Finset.mem_sdiff.mp r.property).1))⟩,
      (Finset.mem_sdiff.mp r.property).1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcount : Nat.card F=S.card-q := by
    calc
      Nat.card F=Nat.card (S \ s.small : Finset L) := Nat.card_congr e
      _ = (S \ s.small).card := by
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      _ = _ := Finset.card_sdiff_of_subset s.small_subset
  refine ⟨⟨h,q,l,fun k => a k.1 k.2,b,Finset.card_le_univ _,
    Finset.card_le_card s.nested,Finset.card_le_card s.small_subset,
    hcount,hi,?_,?_,?_⟩⟩
  · intro k
    exact ha k
  · intro r
    exact hb r
  · intro r hr H
    apply hr
    apply (mem_failed A B y r).mpr
    change B.mulVec (y r) ∈ Submodule.span ℂ (Set.range v)
    rwa [← hspan]

#print axioms exists_witness

end ResearchVerification.Friedland.SquareH2.GroupLayoutSelection
