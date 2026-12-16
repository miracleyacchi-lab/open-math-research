import TrueContact28

/-! A genuine strict H3 failure forces a nonradial tangent relation.
    The two scaling directions per label are counted, not discarded. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b c r : ℕ}

theorem actual_defect28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c)
    (z : TripleMarks28 (expected a b c) a b c → ℂ) :
    2 * expected a b c < finrank ℂ (jacKernel28 z) := by
  let r := expected a b c
  let A := ((jac28 r a b c).map (MvPolynomial.eval z)).mulVecLin
  have hne : LinearMap.range A ≠ ⊤ := by
    intro h
    exact hfail (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl : finrank ℂ (LinearMap.range A) < a*(b*c) := by
    have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    simpa only [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_fin] using hu
  have hpos : 0 < a+b+c-2 := by have := hs.first; omega
  have he : a*b*c ≤ (a+b+c-2)*r := (ceilDiv_le_iff_le_mul hpos).mp le_rfl
  have hf : r * (a+(b+c)) = (a+b+c-2)*r + 2*r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ a+b+c),Nat.mul_comm]
    simp only [Nat.add_assoc]
  have hk := A.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,hf] at hk
  rw [Nat.mul_assoc] at he
  change 2*r < finrank ℂ (LinearMap.ker A)
  omega

theorem pair_zero28 (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r) (x : Fin a) (y : Fin b)
    (hz : Radial25 (z ∘ Sum.inl) i y x ≠ 0)
    (u : Vel28 r a b c → ℂ)
    (h : component28 z i u ∈ Submodule.span ℂ {Radial25 (z ∘ Sum.inl) i})
    (hx : u (i,.inl x) = 0) (hy : u (i,.inr (.inl y)) = 0) :
    (∀ k, u (i,.inl k) = 0) ∧ (∀ j, u (i,.inr (.inl j)) = 0) := by
  obtain ⟨α,hα⟩ := Submodule.mem_span_singleton.mp h
  have he : component28 z i u y x = 0 := by simp [component28,pairMap28,hx,hy]
  have hα0 : α = 0 := by
    have e : α * Radial25 (z ∘ Sum.inl) i y x = 0 :=
      (congrFun (congrFun hα y) x).trans he
    exact (mul_eq_zero.mp e).resolve_right hz
  rw [hα0,zero_smul] at hα
  change z (.inl (i,.inr y)) * z (.inl (i,.inl x)) ≠ 0 at hz
  constructor
  · intro k
    have he' := congrFun (congrFun hα.symm y) k
    change z (.inl (i,.inr y)) * u (i,.inl k) +
      u (i,.inr (.inl y)) * z (.inl (i,.inl k)) = 0 at he'
    rw [hy,zero_mul,add_zero] at he'
    exact (mul_eq_zero.mp he').resolve_left (left_ne_zero_of_mul hz)
  · intro j
    have he' := congrFun (congrFun hα.symm j) x
    change z (.inl (i,.inr j)) * u (i,.inl x) +
      u (i,.inr (.inl j)) * z (.inl (i,.inl x)) = 0 at he'
    rw [hx,mul_zero,zero_add] at he'
    exact (mul_eq_zero.mp he').resolve_right (right_ne_zero_of_mul hz)

theorem third_zero28 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (u : Vel28 r a b c → ℂ) (hu : u ∈ jacKernel28 z)
    (hx : ∀ i k, u (i,.inl k) = 0) (hy : ∀ i j, u (i,.inr (.inl j)) = 0) :
    ∀ i k, u (i,.inr (.inr k)) = 0 := by
  rw [Fintype.linearIndependent_iff] at hr
  intro i k
  apply hr (fun t => u (t,.inr (.inr k))) _ i
  funext j l
  have h := congrFun (show ((jac28 r a b c).map (MvPolynomial.eval z)).mulVec u = 0 from
    LinearMap.mem_ker.mp hu) (l,j,k)
  rw [jac_action28] at h
  simp only [hx,hy,zero_mul,mul_zero,zero_add] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Radial25,Function.comp_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro t _
  ring

#print axioms actual_defect28
#print axioms pair_zero28
#print axioms third_zero28
end
end RectangularH3.FortyEight
