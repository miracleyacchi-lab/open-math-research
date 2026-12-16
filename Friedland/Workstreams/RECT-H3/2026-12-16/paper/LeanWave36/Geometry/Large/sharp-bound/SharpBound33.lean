import StarField32
import QuotaRoute32
import PencilGauge32
import WordMovement31

/-! The projected kernel of the compatible velocity map carries *all*
    true relations at a maximal word, after quotienting the two gauges.
    Counting its dimension avoids discarding the critical slack. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H M w : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem sharp_point32 (u : KernelWord31 r a b c) (hk : WordKer31 u)
    (hmax : WordMax32 r a b c H) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (hd : finrank ℂ (wordSpace31 u z) = r+H)
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i)
    (ha : 2 ≤ a+b+c)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hc : ∀ i, finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) ≤ w) :
    r*(a+b+c-2) + c*H ≤ finrank ℂ (jacImage28 z) +
      (H*w + ∑ i, finrank ℂ (wordPlane31 u z i)) := by
  let S := wordSpanQ31 u z
  let W := compatible31 S (tangentQ31 z) (wordY31 u z)
  let A := (combine31 z).domRestrict W
  have hQ : finrank ℂ S = H := by
    have he := quotient_above28 (wordSpace31 u z) (radialSpan28 z) le_sup_left
    have hR : finrank ℂ (radialSpan28 z) = r := by
      unfold radialSpan28
      rw [finrank_span_eq_card hr,Fintype.card_fin]
    unfold S wordSpanQ31
    omega
  have h₁ : r*(a+b+c-2) ≤ finrank ℂ (jacImage28 z) + finrank ℂ (LinearMap.ker A) :=
    kernel_charge32 ha z hr hT W (all_compatible32 u hk hmax z hr hm hd)
  have h₂ : c*H ≤ finrank ℂ (LinearMap.range A) := by
    apply word_targets31 S (wordY31 u z) (word_span31 u z) hQ
    intro t k
    exact ⟨⟨_,word_compatible31 u F hF z hz t k⟩,
      combine_slice31 z _ k _ (derived_jac31 u hk z t k)⟩
  have h₃ : finrank ℂ W ≤ H*w + ∑ i, finrank ℂ (wordPlane31 u z i) :=
    word_motion31 S _ _ (word_span31 u z) hQ hc
  have h₄ := A.finrank_range_add_finrank_ker.trans_le h₃
  omega

theorem sharp_regime32 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H M : ℕ), WordSym31 u ∧ WordKer31 u ∧
      WordMax32 (expected a b c) a b c H ∧ WordWindow31 a b c H M ∧
      expected a b c*(a+b+c-2) + c*H < a*b*c + H*(L a b-M) + expected a b c*M ∧
      Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
        (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
          (wordSpace31 u z).mkQ) = L a b-M)) := by
  let r := expected a b c
  have hr := expected_pos_lt_product hs
  have ha := hs.first
  have hb := hs.ordered₁
  obtain ⟨u,H,hu,hk,hH,hE,hmax,hd⟩ := word_maximum32 hs hf
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨w,hw⟩ := word_uniform_cost31 u hu hr.1
  let M := L a b-w
  have hcommon := ((hd.and hw).and (tangent_exact31 hs)).and
    (lift_open28 (radial_independent28 hr.2.le))
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hT := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  obtain ⟨z,⟨⟨⟨⟨⟨hz,hwz⟩,ht⟩,hi⟩,htrans⟩,hm⟩,hzF⟩ :=
    (((hcommon.and (lift_open28 hT)).and (max_rank28 (jac28 r a b c))).and hF).nonempty
  have hlocal (z : TripleMarks28 r a b c → ℂ) (i)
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
  have ht' := fun i => hlocal z i (ht i) (hwz i)
  have hcost := sharp_point32 u hk hmax z hi hm hz htrans (by omega) F hF hzF
    (fun i => (ht' i).1.le)
  have he : (∑ i, finrank ℂ (wordPlane31 u z i)) = expected a b c*M := by
    simp [fun i => (ht' i).2.1]
  rw [he] at hcost
  have hne : jacImage28 z ≠ ⊤ := by
    intro h
    exact hf (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc] at hl
  have hlo : a*b*c ≤ (a+b+c-2)*expected a b c :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl
  rw [Nat.mul_comm (a+b+c-2)] at hlo
  let i : Fin r := ⟨0,hr.1⟩
  have hsum := (ht' i).2.2
  have hq : finrank ℂ (wordSpanQ31 u z) = H := by
    have hq' := quotient_above28 (wordSpace31 u z) (radialSpan28 z) le_sup_left
    have hR : finrank ℂ (radialSpan28 z) = r := by
      unfold radialSpan28
      rw [finrank_span_eq_card hi,Fintype.card_fin]
    unfold wordSpanQ31
    omega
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
  refine ⟨u,H,M,hu,hk,hmax,⟨hH,hE,hM,hMH,by omega,?_⟩,?_,hcommon.mono ?_⟩
  · rw [hdiff]
    omega
  · rw [hdiff]
    omega
  · rintro z' ⟨⟨⟨hx,hxw⟩,hxt⟩,_⟩
    exact ⟨hx,fun j => (hlocal z' j (hxt j) (hxw j)).2.1,by rwa [hdiff]⟩

#print axioms sharp_point32
#print axioms sharp_regime32
end
end RectangularH3.FortyEight


/-! Integer consequences of charging all gauges. Formulas are written
    without subtraction of the critical slack from truncated naturals. -/
namespace RectangularH3.FortyEight

theorem sharp_cancel32 {r c E H M w : ℕ}
    (hr : H ≤ r) (hs : r*(w+M+c) + c*H < (r+E)*c + H*w + r*M) :
    w*(r-H) < c*(E-H) := by
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.mul_comm r w,Nat.mul_comm E c,
    Nat.mul_comm H w] at hs
  rw [Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left w hr
  omega

theorem sharp_gap32 {r c E H w : ℕ}
    (he : H+c ≤ r)
    (hs : w*(r-H) < c*(E-H)) :
    H+w < E := by
  have h := (Nat.mul_le_mul_left w (show c ≤ r-H by omega)).trans_lt hs
  rw [Nat.mul_comm w c] at h
  have := Nat.lt_of_mul_lt_mul_left h
  omega

theorem sharp_star32 {r c E H w : ℕ} (hr : E ≤ r) (he : H+c ≤ r)
    (hs : w*(r-H) < c*(E-H)) (ht : 2*(E-H) ≤ w*(w+1)) :
    2 ≤ w ∧ w < c ∧ 2*(r-E) < (w+1)*(c-w) := by
  have hg := sharp_gap32 he hs
  have hw : 2 ≤ w := by
    by_contra! hn
    rcases (show w = 0 ∨ w = 1 by omega) with h|h <;> subst w <;> omega
  have hlt : w < c := by
    have h := (Nat.mul_le_mul_left w (Nat.sub_le_sub_right hr H)).trans_lt hs
    exact Nat.lt_of_mul_lt_mul_right h
  have h₁ : w*(r-E) < (E-H)*(c-w) := by
    rw [show r-H = (r-E)+(E-H) by omega, Nat.mul_add,Nat.mul_comm c (E-H),
      Nat.mul_comm w (E-H)] at hs
    rw [Nat.mul_sub (E-H)]
    omega
  have h₂ := (Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0 < 2))
  rw [← Nat.mul_assoc 2 (E-H)] at h₂
  have h₃ := h₂.trans_le (Nat.mul_le_mul_right (c-w) ht)
  rw [← Nat.mul_assoc 2 w,Nat.mul_comm 2 w,Nat.mul_assoc,Nat.mul_assoc] at h₃
  exact ⟨hw,hlt,Nat.lt_of_mul_lt_mul_left h₃⟩

#print axioms sharp_cancel32
#print axioms sharp_gap32
#print axioms sharp_star32
end RectangularH3.FortyEight


/-! A single simultaneous maximal word supplies all inequalities; no
    comparison of dimensions obtained from different kernel vectors. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c H M : ℕ}

theorem word_erase31 (hs : Strict a b c)
    (u : KernelWord31 (expected a b c) a b c) (hu : WordKer31 u)
    (hd : Contact.Generic (fun z => finrank ℂ (wordSpace31 u z) = expected a b c+H)) :
    H ≤ expected a b c-c := by
  let r := expected a b c
  obtain ⟨t,out,hout⟩ := owner_partition28 (strict_labels28 hs).le
  obtain ⟨z,⟨hz,hr⟩,ht⟩ := ((hd.and (lift_open28 (radial_independent28
    (expected_pos_lt_product hs).2.le))).and (z_marks29 t le_rfl)).nonempty
  let U := Submodule.span ℂ (Set.range (wordY31 u z ∘ out))
  let S := U.comap (radialSpan28 z).mkQ
  have h₀ (l) (h : l ∉ Set.range t) : component28 z l (eval z ∘ u) ∈ S := by
    obtain ⟨i,rfl⟩ := (show l ∈ Set.range out by rw [← compl_compl (Set.range out),hout];exact h)
    exact Submodule.mem_comap.mpr (Submodule.subset_span (Set.mem_range_self i))
  have h₁ := recover_omitted29 z t ht S (Submodule.le_comap_mkQ _ _) _ (hu z) h₀
  have h₂ : wordSpanQ31 u z ≤ U := by
    unfold wordSpanQ31
    rw [← word_span31]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h₁ i
  have hR : finrank ℂ (radialSpan28 z) = r := by
    unfold radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have h₃ := quotient_above28 (wordSpace31 u z) (radialSpan28 z) le_sup_left
  have h₄ : finrank ℂ U ≤ r-c := by
    have h := LinearMap.finrank_range_le (Fintype.linearCombination ℂ (wordY31 u z ∘ out))
    rw [Fintype.range_linearCombination,finrank_pi,Fintype.card_fin] at h
    exact h
  have h := (Submodule.finrank_mono h₂).trans h₄
  unfold wordSpanQ31 at h
  unfold r at h hR
  omega

def SharpWindow33 (a b c H M : ℕ) : Prop :=
  let r := expected a b c
  let E := deficit a b c
  let w := L a b-M
  WordWindow31 a b c H M ∧ H+c ≤ r ∧ H+w < E ∧
    w*(r-H) < c*(E-H) ∧ 2*(E-H) ≤ w*(w+1) ∧
    2 ≤ w ∧ w < c ∧ 2*(r-E) < (w+1)*(c-w)

theorem long_sharp33 (hs : Strict a b c) (hc : L a b ≤ c) (hf : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H M : ℕ),
      WordSym31 u ∧ WordKer31 u ∧ WordMax32 (expected a b c) a b c H ∧ SharpWindow33 a b c H M ∧
      Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
        (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
        (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
          (wordSpace31 u z).mkQ) = L a b-M)) := by
  obtain ⟨u,H,M,hu,hk,hmax,hwin,hcost,hg⟩ := sharp_regime32 hs hf
  let r := expected a b c
  let E := deficit a b c
  let w := L a b-M
  have ha := hs.first
  have hr : r + E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hc' : c < r := strict_labels28 hs
  have hm := hwin.2.2.2.2.1
  have hd := hg.mono fun _ h => h.1
  have he : H+c ≤ r := by
    have h : H ≤ r-c := word_erase31 hs u hk hd
    omega
  have hq : w*(r-H) < c*(E-H) := by
    apply sharp_cancel32 (M:=M) (by omega)
    rw [hr,show w+M+c = a+b+c-2 by unfold w L;unfold L at hm;omega]
    exact hcost
  have hb := (hs.ordered₂.trans (strict_labels28 hs)).le
  have ht : 2*(E-H) ≤ w*(w+1) := by
    have h := star_limit31 (w:=w) u hu (hs.ordered₁.trans hb) hb hd
      (hg.mono fun _ h i => (h.2.2 i).le)
    change 2*(a*b) ≤ 2*(r+H)+w*(w+1) at h
    omega
  have hE : E ≤ r := by
    have h : 2*E ≤ a*b := deficit_scale32 (q:=2) hs (by omega)
    omega
  exact ⟨u,H,M,hu,hk,hmax,⟨hwin,he,sharp_gap32 he hq,hq,ht,sharp_star32 hE he hq ht⟩,hg⟩

theorem force_cost33 (h : SharpWindow33 a b c H M) :
    2*(expected a b c-deficit a b c) / c ≤ L a b-M := by
  obtain ⟨_,_,_,_,_,_,hlt,he⟩ := h
  have hp : 0 < c := by omega
  have h' := he.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h'' := (Nat.div_lt_iff_lt_mul hp).mpr h'
  exact Nat.le_of_lt_succ h''

theorem grid_of_long_sharp33 (hs : Strict a b c) (hc : L a b ≤ c)
    (h : ∀ H M, ¬ SharpWindow33 a b c H M) :
    GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨_,H,M,_,_,_,hw,_⟩ := long_sharp33 hs hc hf
  exact h H M hw

#print axioms word_erase31
#print axioms long_sharp33
#print axioms force_cost33
#print axioms grid_of_long_sharp33
end
end RectangularH3.FortyEight
