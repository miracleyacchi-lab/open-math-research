import RealRelation28
import KernelOrbit28
import MarkReindex

/-! On one common open each label carries a nonradial component of a
    genuine relation. Different labels may use different relations. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

theorem line_open28 (R Y : Fin b → Fin a → MvPolynomial σ ℂ) (z : σ → ℂ)
    (hr : sectionValue28 z R ≠ 0)
    (hy : sectionValue28 z Y ∉ Submodule.span ℂ {sectionValue28 z R}) :
    Contact.Generic (fun x : σ → ℂ =>
      sectionValue28 x Y ∉ Submodule.span ℂ {sectionValue28 x R}) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hj
  change eval z (R j k) ≠ 0 at hk
  have he : ∃ l m, eval z (Y l m) * eval z (R j k) ≠ eval z (Y j k) * eval z (R l m) := by
    by_contra! h
    apply hy
    apply Submodule.mem_span_singleton.mpr
    refine ⟨eval z (Y j k) / eval z (R j k),?_⟩
    funext l m
    change (eval z (Y j k) / eval z (R j k)) * eval z (R l m) = eval z (Y l m)
    rw [div_mul_eq_mul_div,div_eq_iff hk]
    exact (h l m).symm
  obtain ⟨l,m,hm⟩ := he
  refine ⟨Y l m * R j k - Y j k * R l m,?_,?_⟩
  · intro h
    have ht := congrArg (eval z) h
    rw [map_sub,map_mul,map_mul,map_zero,sub_eq_zero] at ht
    exact hm ht
  · intro x hx h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    have hv (i s) : t * eval x (R i s) = eval x (Y i s) := congrFun (congrFun ht i) s
    apply hx
    rw [map_sub,map_mul,map_mul,← hv,← hv]
    ring

def Active28 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) : Prop :=
  ∃ u ∈ jacKernel28 z, component28 z i u ∉ Submodule.span ℂ {Radial25 (z ∘ Sum.inl) i}

theorem one_active28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    ∃ i : Fin (expected a b c),
      Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ => Active28 z i) := by
  let r := expected a b c
  have hr : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      LinearIndependent ℂ (Radial25 (z ∘ Sum.inl))) := by
    obtain ⟨q,hq,hf⟩ := radial_independent28 (expected_pos_lt_product hs).2.le
    refine ⟨rename Sum.inl q,?_,?_⟩
    · intro he
      exact hq ((rename_injective _ Sum.inl_injective) (by simpa using he))
    · intro z hz
      apply hf
      simpa only [eval_rename] using hz
  obtain ⟨z,hz,hm⟩ := (hr.and (max_rank28 (jac28 r a b c))).nonempty
  obtain ⟨u,i,hu,hne⟩ := nonradial_relation28 z hz (actual_defect28 hs hfail z)
  obtain ⟨w,hw,hg⟩ := section_at_max28 _ z hm u (LinearMap.mem_ker.mp hu)
  let R : Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun j k => X (.inl (i,.inr j)) * X (.inl (i,.inl k))
  let Y : Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ :=
    fun j k => X (.inl (i,.inr j)) * w (i,.inl k) +
      w (i,.inr (.inl j)) * X (.inl (i,.inl k))
  have er (x) : sectionValue28 x R = Radial25 (x ∘ Sum.inl) i := by
    funext j k
    simp [sectionValue28,R,Radial25]
  have ey (x) : sectionValue28 x Y = component28 x i (eval x ∘ w) := by
    funext j k
    simp [sectionValue28,Y,component28,pairMap28]
  have ho := line_open28 R Y z (by rw [er]; exact hz.ne_zero i) (by rw [er,ey,hw]; exact hne)
  refine ⟨i,(hg.and ho).mono ?_⟩
  rintro x ⟨hx,hx'⟩
  rw [er,ey] at hx'
  exact ⟨_,LinearMap.mem_ker.mpr hx,hx'⟩

theorem every_label28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, Active28 z i) := by
  classical
  obtain ⟨i,hi⟩ := one_active28 hs hfail
  apply Contact.generic_forall
  intro j
  let τ := Equiv.swap i j
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hi).mono
  rintro z ⟨u,hu,hne⟩
  have hτ : τ i = j := Equiv.swap_apply_left i j
  rw [← hτ]
  refine ⟨_,move_jac28 z τ u hu,?_⟩
  have he : component28 z (τ i) (u ∘ moveVel28 a b c τ.symm) =
      component28 (z ∘ moveTriples28 a b c τ) i u := by
    funext l k
    simp [component28,pairMap28,moveVel28,moveTriples28]
  rw [he]
  exact hne

#print axioms line_open28
#print axioms one_active28
#print axioms every_label28
end
end RectangularH3.FortyEight
