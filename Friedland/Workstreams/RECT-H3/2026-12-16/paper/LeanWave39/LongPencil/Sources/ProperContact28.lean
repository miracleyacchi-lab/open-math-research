import ThirdSlice28
import TrueEquations28

/-! Canonical effective dimension of contact under failure. The upper
    bound uses differentiation of the *actual* addition matrix. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem by_third_slices28 (T : Fin a × Fin b × Fin c → ℂ) :
    (∑ k : Fin c, thirdSlice28 a b k (fun j i => T (i,j,k))) = T := by
  funext ⟨i,j,l⟩
  simp [Finset.sum_apply,thirdSlice28]

theorem proper_actual28 (hfail : ¬ SpanAt a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) < a*b) := by
  let r := expected a b c
  apply (max_rank28 (jac28 r a b c)).mono
  intro z hm
  have hne : trueSpace28 z ≠ ⊤ := by
    intro he
    apply hfail
    apply actual_surjective28.mpr
    refine ⟨z,?_⟩
    intro T
    change T ∈ jacImage28 z
    rw [← by_third_slices28 T]
    apply Submodule.sum_mem
    intro k _
    apply slice_contact28 z hm k
    rw [he]
    trivial
  have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi_fintype] at h
  simpa [finrank_pi,mul_comm] using h

theorem true_constant28 (r a b c : ℕ) :
    ∃ n : ℕ, Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = n) := by
  obtain ⟨K,_,hK⟩ := polynomial_charts28 (jac28 r a b c)
  let M := trueGenerators28 K
  obtain ⟨x,hx⟩ := (max_rank28 M).nonempty
  refine ⟨Gale.rankC (M.map (eval x)),(hK.and (max_rank28 M)).mono ?_⟩
  intro z hz
  have hinj : Function.Injective (flat28 a b) := by
    intro u v he
    funext j k
    exact congrFun he (j,k)
  have he := (Submodule.equivMapOfInjective (flat28 a b) hinj (trueSpace28 z)).finrank_eq
  rw [← true_range28 K z hz.1.1] at he
  exact he.trans (le_antisymm (hx z) (hz.2 x))

theorem true_interval28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    ∃ H : ℕ, 0 < H ∧ H < deficit a b c ∧
      Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
        finrank ℂ (trueSpace28 z) = expected a b c + H ∧
          ∀ i, ∃ u ∈ jacKernel28 z, component28 z i u ∉ radialSpan28 z) := by
  obtain ⟨n,hn⟩ := true_constant28 (expected a b c) a b c
  obtain ⟨z,⟨hz,hz'⟩,hp⟩ :=
    ((hn.and (true_positive28 hs hfail)).and (proper_actual28 hfail)).nonempty
  unfold deficit
  refine ⟨n - expected a b c,by omega,by omega,(hn.and (full_active28 hs hfail)).mono ?_⟩
  intro x hx
  exact ⟨hx.1.trans (by omega),hx.2⟩

#print axioms by_third_slices28
#print axioms proper_actual28
#print axioms true_constant28
#print axioms true_interval28
end
end RectangularH3.FortyEight
