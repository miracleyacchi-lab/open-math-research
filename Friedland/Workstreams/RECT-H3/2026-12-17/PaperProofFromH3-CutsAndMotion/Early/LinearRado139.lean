import RadoQuotient139
import Mathlib.Data.Finset.Card

/-! Finite linear Rado theorem as used in the final quotient choice in
BOUNDARY. Tight proper subsets are removed through their actual total
span. If none exists, one may quotient by one selected line. -/
namespace RectangularH3.OddBoundary139

open Module Submodule

universe u v w

private def Hall {K : Type w} {V : Type v} {I : Type u}
    [Field K] [AddCommGroup V] [Module K V]
    (U : I → Submodule K V) (S : Finset I) : Prop :=
  ∀ T ⊆ S, T.card ≤ finrank K (joint U T)

private theorem projected_tight {K : Type w} {V : Type v} {I : Type u}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq I]
    {U : I → Submodule K V} {S T : Finset I} (hT : T⊆S)
    (hall : Hall U S) (tight : finrank K (joint U T)=T.card) :
    Hall (fun i => (U i).map (joint U T).mkQ) (S\T) := by
  intro Q hQ
  have disj : Disjoint T Q := Finset.disjoint_left.mpr
    (fun i hi hqi => (Finset.mem_sdiff.mp (hQ hqi)).2 hi)
  have un : T∪Q⊆S := Finset.union_subset hT (hQ.trans Finset.sdiff_subset)
  have hr := hall (T∪Q) un
  have hc := Finset.card_union_of_disjoint disj
  rw [hc, show joint U (T∪Q)=joint U T⊔joint U Q from Finset.sup_union] at hr
  have hd := quotient_joint_dim (joint U T) (joint U Q)
  rw [tight] at hd
  rw [joint_map]
  omega

private theorem projected_line {K : Type w} {V : Type v} {I : Type u}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq I]
    {U : I → Submodule K V} {S : Finset I} {i : I} (hi : i∈S)
    {H : Submodule K V} (hH : finrank K H=1)
    (strict : ∀ Q⊆S, Q.Nonempty → Q.card<S.card → Q.card<finrank K (joint U Q)) :
    Hall (fun j => (U j).map H.mkQ) (S\{i}) := by
  intro Q hQ
  by_cases h0 : Q.Nonempty
  · have hQS := hQ.trans Finset.sdiff_subset
    have hiQ : i∉Q := fun hiQ => (Finset.mem_sdiff.mp (hQ hiQ)).2 (by simp)
    have hproper : Q.card<S.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hQS,fun h => hiQ (h ▸ hi)⟩)
    have hR := strict Q hQS h0 hproper
    have hd := quotient_joint_dim H (joint U Q)
    have hmon : finrank K (joint U Q) ≤ finrank K ↥(H ⊔ joint U Q) :=
      Submodule.finrank_mono le_sup_right
    rw [hH] at hd
    rw [joint_map]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h0]

private theorem combine_lifts {K : Type w} {V : Type v} {I : Type u}
    [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]
    {U : I → Submodule K V} {S T : Finset I} (hT : T⊆S) (H : Submodule K V)
    (x : I→V) (hx : LinearIndepOn K x (↑T : Set I))
    (xH : ∀ i∈T, x i∈U i ∧ x i∈H)
    (y : I→V ⧸ H) (hy : LinearIndepOn K y (↑(S\T) : Set I))
    (yU : ∀ i∈S\T, y i∈(U i).map H.mkQ) :
    ∃ z : I→V, LinearIndepOn K z (↑S : Set I) ∧ ∀ i∈S, z i∈U i := by
  classical
  let w (i : I) : V := if hi : i∈S\T then Classical.choose (Submodule.mem_map.mp (yU i hi)) else x i
  have wT : Set.EqOn x w (↑T : Set I) := by
    intro i hi
    have hn : i∉S\T := fun hz => (Finset.mem_sdiff.mp hz).2 hi
    unfold w
    rw [dif_neg hn]
  have wQ : ∀ i∈S\T, w i∈U i ∧ H.mkQ (w i)=y i := by
    intro i hi
    simpa only [w,dif_pos hi] using Classical.choose_spec (Submodule.mem_map.mp (yU i hi))
  have hproj : Set.EqOn y (fun i => H.mkQ (w i)) (↑(S\T) : Set I) := by
    intro i hi
    exact (wQ i hi).2.symm
  have hw : LinearIndepOn K w (↑T ∪ ↑(S\T) : Set I) :=
    merge_across_quotient (hx.congr wT) (fun i hi => wT hi ▸ (xH i hi).2) (hy.congr hproj)
  have hsets : (↑T ∪ ↑(S\T) : Set I) = ↑S := by
    rw [← Finset.coe_union,Finset.union_comm,Finset.sdiff_union_of_subset hT]
  rw [hsets] at hw
  refine ⟨w,hw,fun i hi => ?_⟩
  by_cases hit : i∈T
  · exact wT hit ▸ (xH i hit).1
  · exact (wQ i (Finset.mem_sdiff.mpr ⟨hi,hit⟩)).1

/-- Uniform induction: the ambient type may change to a quotient while
the finite original label type and the scalar field remain fixed. -/
private theorem select_by_size (K : Type w) (I : Type u) [Field K] [DecidableEq I]
    (n : ℕ) : ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (U : I → Submodule K V) (S : Finset I), S.card=n → Hall U S →
      ∃ z : I→V, LinearIndepOn K z (↑S : Set I) ∧ ∀ i∈S, z i∈U i := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ U S hS hall
    by_cases hs : S.Nonempty
    · have growth {T : Finset I} (hst : T⊆S) (hnt : T.Nonempty) : (S\T).card<n := by
        have hc := Finset.card_sdiff_add_card_eq_card hst
        have hp := Finset.card_pos.mpr hnt
        omega
      by_cases tight : ∃ T⊆S, T.Nonempty ∧ T.card<S.card ∧ finrank K (joint U T)=T.card
      · obtain ⟨T,hT,hT₀,hTlt,htight⟩ := tight
        obtain ⟨x,hx,xU⟩ := ih T.card (by omega) U T rfl
          (fun P hP => hall P (hP.trans hT))
        let H := joint U T
        obtain ⟨y,hy,yU⟩ := ih (S\T).card (growth hT hT₀)
          (fun i => (U i).map H.mkQ) (S\T) rfl (projected_tight hT hall htight)
        exact combine_lifts hT H x hx (fun i hi => ⟨xU i hi,(show U i ≤ H from Finset.le_sup (f:=U) hi) (xU i hi)⟩) y hy yU
      · obtain ⟨i,hi⟩ := hs
        have hs₁ : ({i} : Finset I)⊆S := Finset.singleton_subset_iff.mpr hi
        have hnon : U i ≠ ⊥ := by
          intro hz
          have hd := hall {i} hs₁
          rw [show joint U {i} = U i from Finset.sup_singleton, hz, finrank_bot] at hd
          simp at hd
        obtain ⟨x,xU,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnon
        let H := span K {x}
        have Hdim : finrank K H=1 := finrank_span_singleton x0
        have hstrict : ∀ P⊆S, P.Nonempty → P.card<S.card → P.card<finrank K (joint U P) := by
          intro P hP hp hlt
          have hh := hall P hP
          by_contra! hle
          exact tight ⟨P,hP,hp,hlt,by omega⟩
        obtain ⟨y,hy,yU⟩ := ih (S\{i}).card (growth hs₁ (by simp))
          (fun j => (U j).map H.mkQ) (S\{i}) rfl (projected_line hi Hdim hstrict)
        have hx : LinearIndepOn K (fun _ : I => x) (↑({i} : Finset I) : Set I) := by
          simpa using ((linearIndepOn_singleton_iff K).mpr x0 : LinearIndepOn K (fun _ : I => x) {i})
        refine combine_lifts hs₁ H (fun _ => x) hx ?_ y hy yU
        intro j hj
        have e : j=i := Finset.mem_singleton.mp hj
        subst j
        exact ⟨xU,Submodule.subset_span (Set.mem_singleton x)⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨fun _ => 0,by simp,by simp⟩

/-- Finite linear Rado theorem: the rank of every sum must dominate the
size of its own set of labels, and this is sufficient. -/
theorem exists_independent_subspace_representatives {K : Type w} {V : Type v} {I : Type u}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : I → Submodule K V) (S : Finset I)
    (hall : ∀ T⊆S, T.card ≤ finrank K (joint U T)) :
    ∃ z : I→V, LinearIndepOn K z (↑S : Set I) ∧ ∀ i∈S, z i∈U i := by
  classical
  exact select_by_size K I S.card U S rfl hall

#print axioms exists_independent_subspace_representatives
end RectangularH3.OddBoundary139
