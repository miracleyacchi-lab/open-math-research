import FlexiblePlane28

/-! Genuine third-axis erasure. Any linear functional on the third
    marks turns one addition-Jacobian relation into a radial sum.
    Dual coordinates on any c marked columns therefore recover the
    omitted pair components modulo the radial space, using the *same*
    relation on all remaining labels. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b c r p : ℕ}

abbrev zMark29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) (k : Fin c) : ℂ :=
  z (.inr (i,k))

theorem z_marks29 (t : Fin p ↪ Fin r) (hp : p ≤ c) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      LinearIndependent ℂ (zMark29 z ∘ t)) := by
  let Z : Fin p × Fin c ↪ TripleMarks28 r a b c :=
    ⟨fun q => .inr (t q.1,q.2),by
      rintro ⟨i,k⟩ ⟨j,l⟩ h
      simpa [t.injective.eq_iff] using h⟩
  exact axis_marks28 Z hp

theorem contracted_radial29 (z : TripleMarks28 r a b c → ℂ)
    (u : Vel28 r a b c → ℂ) (hu : u ∈ jacKernel28 z)
    (f : (Fin c → ℂ) →ₗ[ℂ] ℂ) :
    (∑ i, f (zMark29 z i) • component28 z i u) ∈ radialSpan28 z := by
  let W := fun i k => u (i,Sum.inr (Sum.inr k))
  let R := Radial25 (z ∘ Sum.inl)
  have hm (j : Fin b) (x : Fin a) :
      ∑ i, (component28 z i u j x • zMark29 z i + R i j x • W i) = 0 := by
    funext k
    have h := congrFun (show ((jac28 r a b c).map (MvPolynomial.eval z)).mulVec u = 0 from
      LinearMap.mem_ker.mp hu) (x,j,k)
    rw [jac_action28] at h
    simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    simp [R,W,component28,pairMap28,Radial25,zMark29]
    ring
  have he : (∑ i, f (zMark29 z i) • component28 z i u) + ∑ i, f (W i) • R i = 0 := by
    funext j x
    have h := congrArg f (hm j x)
    simp only [map_sum,map_add,map_smul,smul_eq_mul,map_zero,Finset.sum_add_distrib] at h
    simpa only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm]
      using h
  rw [eq_neg_of_add_eq_zero_left he]
  exact (radialSpan28 z).neg_mem ((radialSpan28 z).sum_mem
    fun i _ => (radialSpan28 z).smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))

theorem recover_omitted29 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin p ↪ Fin r) (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (hS : radialSpan28 z ≤ S)
    (u : Vel28 r a b c → ℂ) (hu : u ∈ jacKernel28 z)
    (hout : ∀ i, i ∉ Set.range t → component28 z i u ∈ S) :
    ∀ i, component28 z i u ∈ S := by
  intro i
  by_cases h : i ∈ Set.range t
  · obtain ⟨l,rfl⟩ := h
    obtain ⟨f,hf⟩ := select_dual28 _ ht l
    have he := (Submodule.Quotient.mk_eq_zero S).mpr (hS (contracted_radial29 z u hu f))
    change S.mkQ (∑ i, f (zMark29 z i) • component28 z i u) = 0 at he
    rw [map_sum,Finset.sum_eq_single (t l)] at he
    · have hone : f (zMark29 z (t l)) = 1 := by simpa using hf l
      rw [hone,one_smul] at he
      exact (Submodule.Quotient.mk_eq_zero S).mp he
    · intro j _ hj
      by_cases hm : j ∈ Set.range t
      · obtain ⟨k,rfl⟩ := hm
        have hn : k ≠ l := fun he => hj (congrArg t he)
        have hzero : f (zMark29 z (t k)) = 0 := by simpa [hn] using hf k
        rw [hzero,zero_smul,map_zero]
      · exact (Submodule.Quotient.mk_eq_zero S).mpr (S.smul_mem _ (hout j hm))
    · simp
  · exact hout i h

#print axioms z_marks29
#print axioms contracted_radial29
#print axioms recover_omitted29
end
end RectangularH3.FortyEight
