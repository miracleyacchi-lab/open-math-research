import OwnerBlock28

/-! The selected exposure tests act on components of one ambient
    relation. They are not independent local rank surrogates. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b c r p d N : ℕ}

theorem owner_line28 (t : Fin p ↪ Fin r) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin p) (u : Fin d → Vel28 r a b c → ℂ) (f : Fin d → ℂ)
    (hi : LinearIndependent ℂ
      ((secondSpace28 (yMark28 z (t i)) (fun l j => u l (t i,.inr (.inl j)))).mkQ ∘
        yMark28 z ∘ others28 t i)) :
    let v := fun j => (∑ l, f l • u l) (t i,.inr (.inl j))
    v ∈ Submodule.span ℂ (Set.range (yMark28 z ∘ t)) →
      v ∈ Submodule.span ℂ {yMark28 z (t i)} := by
  let V := fun l j => u l (t i,Sum.inr (Sum.inl j))
  let W := secondSpace28 (yMark28 z (t i)) V
  let e := Fintype.equivFinOfCardEq (card_other28 i)
  have hi' : LinearIndependent ℂ (fun j : Other28 i => W.mkQ (yMark28 z (t j.val))) := by
    have he := hi.comp e e.injective
    have eq : ((W.mkQ ∘ yMark28 z ∘ others28 t i) ∘ e) =
        fun j => W.mkQ (yMark28 z (t j.val)) := by
      funext j
      simp [others28,e]
    rw [← eq]
    exact he
  apply line_from_others28 (yMark28 z ∘ t) i W (second_mem28 _ V).1 hi'
  have he : (fun j => (∑ l, f l • u l) (t i,.inr (.inl j))) = ∑ l, f l • V l := by
    funext j
    simp [Finset.sum_apply,V]
  rw [he]
  exact W.sum_mem (fun l _ => W.smul_mem _ ((second_mem28 _ V).2 l))

theorem combined_radial28 (t : Fin p ↪ Fin r) (z : TripleMarks28 r a b c → ℂ)
    (hx : LinearIndependent ℂ (xMark28 z ∘ t)) (hy : LinearIndependent ℂ (yMark28 z ∘ t))
    (A : Fin p → Vel28 r a b c → ℂ)
    (hv : ∀ i, (fun j => A i (t i,.inr (.inl j))) ∈
        Submodule.span ℂ (Set.range (yMark28 z ∘ t)) →
      (fun j => A i (t i,.inr (.inl j))) ∈ Submodule.span ℂ {yMark28 z (t i)})
    (h : (∑ i, component28 z (t i) (A i)) ∈
      Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl) ∘ t))) :
    ∀ i, component28 z (t i) (A i) ∈ ownLine28 z (t i) := by
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  let X := xMark28 z ∘ t
  let Y := yMark28 z ∘ t
  let U := fun i k => A i (t i,Sum.inl k) - q i * X i k
  let V := fun i j => A i (t i,Sum.inr (Sum.inl j))
  have he (i j k) : Y i j * U i k + V i j * X i k =
      component28 z (t i) (A i) j k -
        (q i • (Radial25 (z ∘ Sum.inl) ∘ t) i) j k := by
    simp [X,Y,U,V,xMark28,yMark28,component28,pairMap28,Radial25]
    ring
  have hm (j k) : ∑ i, (Y i j * U i k + V i j * X i k) = 0 := by
    simp_rw [he]
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    have hh := congrFun (congrFun hq.symm j) k
    simp only [Finset.sum_apply] at hh
    exact hh
  have hg := radial_blocks28 X U Y V hx hy hv hm
  intro i
  apply Submodule.mem_span_singleton.mpr
  refine ⟨q i,?_⟩
  funext j k
  exact (sub_eq_zero.mp ((he i j k).symm.trans (hg i j k))).symm

#print axioms owner_line28
#print axioms combined_radial28
end
end RectangularH3.FortyEight
