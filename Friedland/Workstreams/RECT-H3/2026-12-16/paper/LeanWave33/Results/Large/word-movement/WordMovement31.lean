import WordRanks31
import WordDerivative31

/-! A moving estimate free of Hessian or support-rank assumptions.
    The single-word rank H and its local tangent intersection rank M
    are genuine geometric dimensions, not integer surrogate budgets. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H M w : ℕ}

theorem quotient_sum31 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S T : Submodule ℂ V) :
    finrank ℂ (T.map S.mkQ) + finrank ℂ S = finrank ℂ (S ⊔ T : Submodule ℂ V) := by
  have h := quotient_above28 (S ⊔ T) S le_sup_left
  have he : S.map S.mkQ = ⊥ := by
    apply bot_unique
    rintro _ ⟨y,hy,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  rwa [Submodule.map_sup,he,bot_sup_eq] at h

theorem quotient_twice31 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q S T : Submodule ℂ V) (h : Q ≤ S) :
    finrank ℂ ((T.map Q.mkQ).map (S.map Q.mkQ).mkQ) = finrank ℂ (T.map S.mkQ) := by
  have h₁ := quotient_sum31 S T
  have h₂ := quotient_above28 S Q h
  have h₃ := quotient_above28 (S ⊔ T) Q (h.trans le_sup_left)
  rw [Submodule.map_sup] at h₃
  have h₄ := quotient_sum31 (S.map Q.mkQ) (T.map Q.mkQ)
  omega

theorem quotient_cut31 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S T : Submodule ℂ V) :
    finrank ℂ (T.map S.mkQ) + finrank ℂ (T ⊓ S : Submodule ℂ V) = finrank ℂ T := by
  have h := (S.mkQ.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ← T.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

theorem tangent_exact31 (hs : Strict a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, finrank ℂ (tangentQ31 z i) = L a b) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := expected_pos_lt_product hs
  apply Contact.generic_forall
  intro i
  let t : Fin 1 ↪ Fin (expected a b c) :=
    ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hX := cross_rank29 t (by omega) (by omega) le_rfl (projected_room28 hs)
  apply (lift_open28 (hX.and (radial_independent28 hr.2.le))).mono
  rintro z ⟨hx,hR⟩
  let Q := radialSpan28 z
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  have hQ : finrank ℂ Q = expected a b c := by
    unfold Q radialSpan28
    rw [finrank_span_eq_card hR,Fintype.card_fin]
  have h₁ := hx.trans (cross_quotient29 _ _ Q (fun j =>
    Submodule.subset_span (Set.mem_range_self j)))
  change 1*b+(a-1)*1+(expected a b c-1) ≤ finrank ℂ Q +
    ∑ _ : Fin 1, finrank ℂ (T.map Q.mkQ) at h₁
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,
    Nat.one_mul,Nat.mul_one] at h₁
  have h₂ := quotient_cut31 Q T
  have h₃ : 0 < finrank ℂ (T ⊓ Q : Submodule ℂ (Pair31 a b)) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨_,⟨pair_radial28 _ i,Submodule.subset_span (Set.mem_range_self i)⟩⟩,
      fun he => hR.ne_zero i (congrArg Subtype.val he)⟩
  have h₀ : finrank ℂ (T.map Q.mkQ) + 1 ≤ finrank ℂ T :=
    (Nat.add_le_add_left (show 1 ≤ finrank ℂ (T ⊓ Q : Submodule ℂ (Pair31 a b)) from h₃)
      (finrank ℂ (T.map Q.mkQ))).trans h₂.le
  have h₄ : finrank ℂ T + 1 ≤ a+b := pair_size28 _ i (hR.ne_zero i)
  change finrank ℂ (T.map Q.mkQ) = _
  unfold L
  omega

def wordPlane31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  tangentQ31 z i ⊓ wordSpanQ31 u z

theorem word_point31 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hH : 0 < H) (hd : finrank ℂ (wordSpanQ31 u z) = H)
    (hc : ∀ i, finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) ≤ w) :
    c*H < H*w + ∑ i, finrank ℂ (wordPlane31 u z i) := by
  have hne : wordY31 u z ≠ 0 := by
    intro he
    have h : wordSpanQ31 u z = ⊥ := by
      unfold wordSpanQ31
      rw [← word_span31,he]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.zero_mem _
    rw [h,finrank_bot] at hd
    omega
  apply word_charge31 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z)
    (word_span31 u z) hd hc hne (fun i => ⟨_,in_tangent30 _ _ _,rfl⟩)
    (combine31 z) (combine_word31 u hu z)
  intro t k
  exact ⟨_,word_compatible31 u F hF z hz t k,
    combine_slice31 z _ k _ (derived_jac31 u hu z t k)⟩

def WordWindow31 (a b c H M : ℕ) : Prop :=
  0 < H ∧ H < deficit a b c ∧ 0 < M ∧ M ≤ H ∧ M ≤ L a b ∧
    c*H < H*(L a b-M) + expected a b c*M

theorem word_movement31 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H M : ℕ), WordSym31 u ∧ WordKer31 u ∧
      WordWindow31 a b c H M ∧ Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
        (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
          (wordSpace31 u z).mkQ) = L a b-M)) := by
  have hr := expected_pos_lt_product hs
  obtain ⟨u,H,hu,hk,hH,hE,hd⟩ := word_interval31 hs hfail
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨w,hw⟩ := word_uniform_cost31 u hu hr.1
  let M := L a b-w
  have hcommon := ((hd.and hw).and (tangent_exact31 hs)).and
    (lift_open28 (radial_independent28 hr.2.le))
  have hlocal (z : TripleMarks28 (expected a b c) a b c → ℂ) (i)
      (h : finrank ℂ (tangentQ31 z i) = L a b)
      (h' : finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
        (wordSpace31 u z).mkQ) = w) :
      finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w ∧
      finrank ℂ (wordPlane31 u z i) = M ∧ w+M = L a b := by
    have he : finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w :=
      (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans h'
    have hq := quotient_cut31 (wordSpanQ31 u z) (tangentQ31 z i)
    rw [he,h] at hq
    unfold wordPlane31 M
    exact ⟨he,by omega,by omega⟩
  obtain ⟨z,⟨⟨⟨hz,hwz⟩,ht⟩,hi⟩,hf⟩ := (hcommon.and hF).nonempty
  have hq : finrank ℂ (wordSpanQ31 u z) = H := by
    have he := quotient_above28 (wordSpace31 u z) (radialSpan28 z) le_sup_left
    have hR : finrank ℂ (radialSpan28 z) = expected a b c := by
      unfold radialSpan28
      rw [finrank_span_eq_card hi,Fintype.card_fin]
    unfold wordSpanQ31
    omega
  have ht' := fun i => hlocal z i (ht i) (hwz i)
  have hcost := word_point31 u hk F hF z hf hH hq (fun i => (ht' i).1.le)
  have he : (∑ i, finrank ℂ (wordPlane31 u z i)) = expected a b c*M := by
    simp [fun i => (ht' i).2.1]
  rw [he] at hcost
  let i : Fin (expected a b c) := ⟨0,hr.1⟩
  have hsum := (ht' i).2.2
  have hMH := (Submodule.finrank_mono (show wordPlane31 u z i ≤ wordSpanQ31 u z from
    inf_le_right)).trans hq.le
  rw [(ht' i).2.1] at hMH
  have hM : 0 < M := by
    by_contra! hn
    have hh : wordSpanQ31 u z = ⊥ := by
      unfold wordSpanQ31
      rw [← word_span31]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have hy : wordY31 u z j ∈ wordPlane31 u z j :=
        ⟨⟨_,in_tangent30 _ _ _,rfl⟩,⟨_,Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_range_self j)),rfl⟩⟩
      rw [Submodule.finrank_eq_zero.mp ((ht' j).2.1.trans (by omega))] at hy
      exact hy
    rw [hh,finrank_bot] at hq
    omega
  have hdiff : L a b-M = w := by omega
  refine ⟨u,H,M,hu,hk,⟨hH,hE,hM,hMH,by omega,by rwa [hdiff]⟩,hcommon.mono ?_⟩
  rintro x ⟨⟨⟨hx,hxw⟩,hxt⟩,_⟩
  exact ⟨hx,fun j => (hlocal x j (hxt j) (hxw j)).2.1,by rwa [hdiff]⟩

#print axioms quotient_twice31
#print axioms tangent_exact31
#print axioms word_point31
#print axioms word_movement31
end
end RectangularH3.FortyEight
