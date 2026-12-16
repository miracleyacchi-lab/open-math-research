import JointPreserve36

/-! Applying the charge, the contact flag and all the prior mixed tests
    to one symmetric word. The extra scalar on the left is the genuine
    ceiling slack r(a+b+c−2)−abc. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c H M K d : ℕ}

def JointGenuine36 (a b c H M : ℕ) : Prop :=
  ∃ (u : KernelWord31 (expected a b c) a b c) (J : ℕ),
    WordSym31 u ∧ WordKer31 u ∧ WordMax32 (expected a b c) a b c H ∧
    JointMax36 (expected a b c) a b c J ∧ Contact.Generic (fun z =>
      finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
      (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
      (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
        (wordSpace31 u z).mkQ) = L a b-M)) ∧
    Contact.Generic (fun z => ∀ i, Gale.rankC ((joint36 u i).map (eval z)) = J)

theorem JointGenuine36.basic (h : JointGenuine36 a b c H M) : GenuineMax33 a b c H M := by
  obtain ⟨u,_,hu,hk,hmax,_,hg,_⟩ := h
  exact ⟨u,hu,hk,hmax,hg⟩

theorem charged_flag36 (hs : Strict a b c) (hf : ¬ SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (ht : M ≤ L a b) (hK : K ≤ a) (hk : deficit a b c ≤ K*(L a b+1-K))
    (hsel : ∀ p < K, d ≤ min M (b-p) ∨ d+p ≤ M+1) :
    expected a b c*(a+b+c-2) + c*H + d*(deficit a b c-H-(L a b-M)) <
      a*b*c + (expected a b c*M + H*(L a b-M)) := by
  let r := expected a b c
  let w := L a b-M
  obtain ⟨u,J,hu,hk',hmax,hj,hg,hjoint⟩ := hv
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hlabels := (hc.trans (strict_labels28 hs)).le
  have hr := expected_pos_lt_product hs
  obtain ⟨F,hF⟩ := word_equations31 u
  have hflag := block_flag34 u hu (hb.trans hlabels) hlabels ⟨0,by omega⟩ ⟨0,by omega⟩
  have hbatch := batch_data34 (word_family31 u hu) hs
    (M:=M) (hg.mono fun _ hz i => (hz.2.1 i).ge)
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hT := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  have h₀ :=
    ((((((hg.and hF).and (local_max34 F)).and hflag).and hbatch).and
      (lift_open28 (radial_independent28 hr.2.le))).and
      (omitted_word34 u hk' (by omega)))
  obtain ⟨z,hz₀,⟨hzT,hzJac⟩,hzj⟩ :=
    (h₀.and (((lift_open28 hT).and (max_rank28 (jac28 r a b c))).and hjoint)).nonempty
  obtain ⟨⟨⟨⟨⟨⟨hz,hzF⟩,hzM⟩,hzflag⟩,hzbatch⟩,hzr⟩,hzo⟩ := hz₀
  obtain ⟨hi,hsym,hI,hall⟩ := hzflag
  let S := wordSpanQ31 u z
  let T := tangentQ31 z
  let Y := wordY31 u z
  let U := block34 u z
  obtain ⟨hS,hD⟩ := pair_ranks34 u z hzr hz.1
  have hw (i) : finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz.2.2 i)
  have hsum : M+w = L a b := by unfold w;omega
  have hth := real_thickness34 u hu z hI hzbatch hi hzr hw hsum hK hk hsel
  have hY (i) : Y i ∈ S := by
    unfold S wordSpanQ31
    rw [← word_span31]
    exact Submodule.subset_span (Set.mem_range_self i)
  let i : Fin r := ⟨0,hr.1⟩
  have ht := telescope34 S T Y hY hzo U hi hsym hth hall r ∅ i (by simp [r]) (by simp)
  have he : U ∅ = ⊥ := block_empty34 u z
  have hsingle : finrank ℂ (U (insert i ∅)) = w := by
    unfold U
    rw [hi,block_empty34,bot_sup_eq,hw]
  change finrank ℂ S = H at hS
  change finrank ℂ (PairQ31 z ⧸ S) = deficit a b c-H at hD
  rw [hsingle,he,finrank_bot,Finset.card_empty,Nat.zero_mul,Nat.sub_zero,Nat.sub_zero,hS,hD] at ht
  have hbase : finrank ℂ (layer34 S T Y ⊥) ≤ expected a b c*M := by
    apply (base_layer34 S T Y).trans
    change (∑ j, finrank ℂ (wordPlane31 u z j)) ≤ expected a b c*M
    simp [hz.2.1]
  have hcharge := layer_charge36 u hk' hmax hj z hzr hzJac hzj hz.1 hzT (by omega) F hF hzF hS hzM
  have hne : jacImage28 z ≠ ⊤ := by
    intro h
    exact hf (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc] at hl
  have h₂ := Nat.add_le_add_right hcharge (d*(deficit a b c-H-w))
  rw [Nat.add_assoc (finrank ℂ (jacImage28 z))] at h₂
  exact h₂.trans_lt (Nat.add_lt_add_of_lt_of_le hl (ht.trans (Nat.add_le_add_right hbase _)))

theorem joint_exists36 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ H M, JointGenuine36 a b c H M ∧ 0 < H ∧ H < deficit a b c ∧ M ≤ H ∧ M ≤ L a b := by
  let r := expected a b c
  have hr := expected_pos_lt_product hs
  obtain ⟨u,H,J,hu,hk,hH,hE,hmax,hj,hgen⟩ := joint_maximum36 hs hf
  obtain ⟨w,hw⟩ := word_uniform_cost31 u hu hr.1
  let M := L a b-w
  have hopen := (((hgen.mono (fun _ hz => hz.1)).and hw).and (tangent_exact31 hs)).and
    (lift_open28 (radial_independent28 hr.2.le))
  have h₀ : Contact.Generic (fun z =>
      finrank ℂ (wordSpace31 u z) = expected a b c+H ∧
      (∀ i, finrank ℂ (wordPlane31 u z i) = M) ∧
      (∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
        (wordSpace31 u z).mkQ) = L a b-M) ∧ M ≤ H) := by
    apply hopen.mono
    rintro z ⟨⟨⟨hz,hz₁⟩,hz₂⟩,hzr⟩
    have hx (i) : w+finrank ℂ (wordPlane31 u z i) = L a b := by
      have he := (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz₁ i)
      change finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = w at he
      have hq := quotient_cut31 (wordSpanQ31 u z) (tangentQ31 z i)
      rw [he,hz₂ i] at hq
      exact hq
    let i : Fin r := ⟨0,hr.1⟩
    have hsum := hx i
    have hq := (pair_ranks34 u z hzr hz).1
    have hMH := (Submodule.finrank_mono (show wordPlane31 u z i ≤ wordSpanQ31 u z from
      inf_le_right)).trans hq.le
    refine ⟨hz,?_,?_,?_⟩
    · intro j
      have h := hx j
      unfold M
      omega
    · intro j
      rw [hz₁ j]
      unfold M
      omega
    · unfold M
      omega
  obtain ⟨_,_,_,_,hm⟩ := h₀.nonempty
  exact ⟨H,M,⟨u,J,hu,hk,hmax,hj,h₀.mono (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1⟩),
    hgen.mono (fun _ hz => hz.2)⟩,hH,hE,hm,Nat.sub_le _ _⟩

theorem charged_sharp36 (hs : Strict a b c) (hc : L a b ≤ c) (hf : ¬ SpanAt a b c) :
    ∃ H M, JointGenuine36 a b c H M ∧ SharpWindow33 a b c H M := by
  obtain ⟨H,M,hj,hH,hE,hMH,hm⟩ := joint_exists36 hs hf
  let r := expected a b c
  let E := deficit a b c
  let w := L a b-M
  have ha := hs.first
  have hr : r + E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hc' : c < r := strict_labels28 hs
  have he₀ : E ≤ a*(L a b+1-a) := by
    rw [show L a b+1-a=b-1 by have := hs.ordered₁;unfold L;omega,
      Nat.mul_sub,Nat.mul_one]
    have := hs.ordered₁
    have := hs.ordered₂
    omega
  have hcost := charged_flag36 (d:=0) hs hf hj hm le_rfl he₀ (fun _ _ => Or.inl (Nat.zero_le _))
  rw [Nat.zero_mul,Nat.add_zero,← Nat.add_assoc (a*b*c),Nat.add_comm (a*b*c) (expected a b c*M)] at hcost
  have hcost' : r*(a+b+c-2) + c*H < a*b*c + H*w + r*M := by unfold r w;omega
  have hlo : a*b*c ≤ (a+b+c-2)*expected a b c :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl
  rw [Nat.mul_comm (a+b+c-2)] at hlo
  have hmov : c*H < H*w+r*M := by unfold r w at *;omega
  have hM : 0 < M := by
    by_contra! he
    rw [show M=0 by omega,Nat.mul_zero,Nat.add_zero] at hmov
    have hw : w ≤ c := (Nat.sub_le _ _).trans hc
    exact (Nat.not_le_of_lt hmov) ((Nat.mul_le_mul_left H hw).trans_eq (Nat.mul_comm _ _))
  have hwin : WordWindow31 a b c H M := ⟨hH,hE,hM,hMH,hm,hmov⟩
  obtain ⟨u,hu,hk,hmax,hg⟩ := hj.basic
  have hd := hg.mono fun _ h => h.1
  have he : H+c ≤ r := by
    have h : H ≤ r-c := word_erase31 hs u hk hd
    omega
  have hq : w*(r-H) < c*(E-H) := by
    apply sharp_cancel32 (M:=M) (by omega)
    rw [hr,show w+M+c = a+b+c-2 by unfold w L;unfold L at hm;omega]
    exact hcost'
  have hb := (hs.ordered₂.trans (strict_labels28 hs)).le
  have ht : 2*(E-H) ≤ w*(w+1) := by
    have h := star_limit31 (w:=w) u hu (hs.ordered₁.trans hb) hb hd
      (hg.mono fun _ h i => (h.2.2 i).le)
    change 2*(a*b) ≤ 2*(r+H)+w*(w+1) at h
    omega
  have hE : E ≤ r := by
    have h : 2*E ≤ a*b := deficit_scale32 (q:=2) hs (by omega)
    omega
  exact ⟨H,M,hj,hwin,he,sharp_gap32 he hq,hq,ht,sharp_star32 hE he hq ht⟩

#print axioms JointGenuine36.basic
#print axioms charged_flag36
#print axioms joint_exists36
#print axioms charged_sharp36
end
end RectangularH3.FortyEight
