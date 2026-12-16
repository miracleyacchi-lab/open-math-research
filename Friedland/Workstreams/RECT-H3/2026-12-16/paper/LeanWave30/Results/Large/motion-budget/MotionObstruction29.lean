import UniformMotion29
import KernelBudget29

/-! Arithmetic obstructions obtained from the same actual relation
    system. The sufficient criterion below has no incidence hypotheses:
    every numerical test still has to be proved in its stated range. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r m H : ℕ}

theorem full_cost29 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hr : Radial25 (z ∘ Sum.inl) i ≠ 0) (hm : m ≤ finrank ℂ (motion29 z i)) :
    finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (trueSpace28 z).mkQ)
      + m + 2 ≤ a+b := by
  obtain ⟨u,hu,hi⟩ := (full_iff_rank29 z i).mpr hm
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  have ht (l) : component28 z i (u l) ∈ T ⊓ trueSpace28 z :=
    ⟨⟨(fun x => u l (i,Sum.inl x),fun j => u l (i,Sum.inr (Sum.inl j))),rfl⟩,
      true_component28 z i _ (hu l)⟩
  have h := fiber_cost28 (trueSpace28 z) (radialSpan28 z) T _ hr
    (true_radial28 z i) (Submodule.subset_span (Set.mem_range_self i))
    (pair_radial28 _ i) _ ht hi
  rw [Fintype.card_fin] at h
  have h' := pair_size28 _ i hr
  unfold T at h
  omega

theorem failure_budget29 (hs : Strict a b c) (hf : ¬ SpanAt a b c)
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H))
    (hm : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, finrank ℂ (motion29 z i) = m)) :
    H ≤ (expected a b c-c)*m ∧
      expected a b c*(a+b+c-2) < a*b*c + (expected a b c-c)*m ∧ m+2 ≤ a+b := by
  let r := expected a b c
  have ha := hs.first
  have hb := hs.ordered₁
  have h0 := expected_pos_lt_product hs
  obtain ⟨t,out,htout⟩ := owner_partition28 (strict_labels28 hs).le
  have hout : (Set.range t)ᶜ = Set.range out := by rw [← htout,compl_compl]
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hT := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  obtain ⟨z,⟨⟨⟨hz,hmz⟩,hr⟩,ht⟩,htan⟩ :=
    ((((hd.and hm).and (lift_open28 (radial_independent28 h0.2.le))).and
      (z_marks29 t le_rfl)).and (lift_open28 hT)).nonempty
  have hH := erased_budget29 z t out hout ht hr hz
  have hK := kernel_account29 (by omega) z t out hout ht hr htan
  have he : (∑ j, finrank ℂ (motion29 z (out j))) = (r-c)*m := by
    simp [hmz,r]
  rw [he] at hH hK
  have hne : jacImage28 z ≠ ⊤ := by
    intro h
    exact hf (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc] at hl
  let i : Fin r := ⟨0,h0.1⟩
  have hw := full_cost29 z i (hr.ne_zero i) (hmz i).ge
  exact ⟨hH,hK.trans_lt (Nat.add_lt_add_right hl _),by omega⟩

def FeasiblePair29 (a b c H m : ℕ) : Prop :=
  0 < H ∧ H < deficit a b c ∧ 0 < m ∧ m ≤ H ∧ m+2 ≤ a+b ∧
  H ≤ (expected a b c-c)*m ∧
  expected a b c*(a+b+c-2) < a*b*c + (expected a b c-c)*m

theorem motion_obstruction29 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ H m, FeasiblePair29 a b c H m ∧
      Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
        finrank ℂ (trueSpace28 z) = expected a b c + H ∧
          ∀ i, finrank ℂ (motion29 z i) = m) ∧
      ∀ d ≤ m, ¬ PlaneTest28 a b c H d := by
  obtain ⟨H,hH,hE,hg⟩ := true_interval28 hs hf
  have hd := hg.mono (fun _ h => h.1)
  have hr := expected_pos_lt_product hs
  obtain ⟨m,hm,hg'⟩ := uniform_motion29 hr.1 hr.2.le hd
  obtain ⟨h1,h2,h3⟩ := failure_budget29 hs hf hd hg'
  have hpos : 0 < m := by
    by_contra! hn
    rw [show m=0 by omega,mul_zero] at h1
    omega
  refine ⟨H,m,⟨hH,hE,hpos,hm,h3,h1,h2⟩,hd.and hg',?_⟩
  intro d hdm
  let i : Fin (expected a b c) := ⟨0,hr.1⟩
  apply no_plane_test28 hs hd i
  exact hg'.mono (fun z hz => full_to_owner29 _ _ ((full_iff_rank29 z i).mpr
    (hdm.trans (hz i).ge)))

theorem grid_of_motion_tests29 (hs : Strict a b c)
    (tests : ∀ H m, FeasiblePair29 a b c H m → ∃ d ≤ m, PlaneTest28 a b c H d) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,m,hg,_,hn⟩ := motion_obstruction29 hs hf
  obtain ⟨d,hd,ht⟩ := tests H m hg
  exact hn d hd ht

#print axioms full_cost29
#print axioms failure_budget29
#print axioms motion_obstruction29
#print axioms grid_of_motion_tests29
end
end RectangularH3.FortyEight
