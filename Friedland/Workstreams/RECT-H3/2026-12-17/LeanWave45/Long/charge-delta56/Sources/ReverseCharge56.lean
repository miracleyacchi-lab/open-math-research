import MeetChart56
import MeetSum56
import ThirdOmission29

/-! Identification of the descending intersections in the twice
quotiented ambient space with the common ambient equation chart. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem raised_arm56 (u : KernelWord31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    raised40 u z i = wordSpace31 u z ⊔ LinearMap.range (pairMap28 (z ∘ Sum.inl) i) := by
  unfold raised40
  congr 1
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact in_tangent30 z i (packLocal30 r c x)
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨Sum.elim x y,rfl⟩

theorem meet_lift56 (u : KernelWord31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (I : Finset (Fin r)) :
    finrank ℂ (meet56 (wordSpanQ31 u z) (tangentQ31 z) I) +
      finrank ℂ (wordSpace31 u z) = finrank ℂ (inside56 u z I) := by
  let Z := radialSpan28 z
  let S := wordSpace31 u z
  let A := wordSpanQ31 u z
  let U := meet56 A (tangentQ31 z) I
  let B := U.comap A.mkQ
  have hl : Z ≤ S := le_sup_left
  have he : B.comap Z.mkQ = inside56 u z I := by
    ext x
    simp only [B,U,Submodule.mem_comap,meet56,inside56,Submodule.mem_iInf]
    have ht (i : Fin r) : A.mkQ (Z.mkQ x) ∈ (tangentQ31 z i).map A.mkQ ↔
        x ∈ raised40 u z i := by
      change x ∈ (((tangentQ31 z i).map A.mkQ).comap A.mkQ).comap Z.mkQ ↔ _
      rw [Submodule.comap_map_mkQ,raised_arm56]
      unfold A wordSpanQ31 tangentQ31
      rw [← Submodule.map_sup,Submodule.comap_map_mkQ,
        sup_eq_right.mpr (hl.trans le_sup_left)]
    exact forall_congr' fun i => forall_congr' fun _ => ht i
  have h₀ := quotient_above28 S Z hl
  have h₁ := quotient_above28 B A (Submodule.le_comap_mkQ _ _)
  have h₂ := quotient_above28 (B.comap Z.mkQ) Z (Submodule.le_comap_mkQ _ _)
  have h₃ : B.map A.mkQ = U := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _
  rw [h₃] at h₁
  rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _),he] at h₂
  change finrank ℂ A + finrank ℂ Z = finrank ℂ S at h₀
  change finrank ℂ U + finrank ℂ A = finrank ℂ B at h₁
  change finrank ℂ U + finrank ℂ S = finrank ℂ (inside56 u z I)
  rw [← h₀,← Nat.add_assoc,h₁]
  exact h₂

theorem meet_sym56 (u : KernelWord31 r a b c) (hu : WordSym31 u) :
    Contact.Generic (fun z => MeetSym56 (wordSpanQ31 u z) (tangentQ31 z)) := by
  apply (inside_symmetric56 u hu).mono
  intro z hz I i j hi hj
  exact Nat.add_right_cancel ((meet_lift56 u z _).trans
    ((hz I i j hi hj).trans (meet_lift56 u z _).symm))

theorem erased_span56 {n : ℕ} (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (e : Fin n ↪ Fin r) (hc : r-n ≤ c) :
    Contact.Generic (fun z => Submodule.span ℂ (Set.range (wordY31 u z ∘ e)) = wordSpanQ31 u z) := by
  classical
  let E := (Set.range e)ᶜ
  have he : Fintype.card E = r-n := by
    unfold E
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  let t := ((Fintype.equivFinOfCardEq he).symm.toEmbedding).trans (Function.Embedding.subtype E)
  have ht : Set.range t = E := by
    ext j
    constructor
    · rintro ⟨m,rfl⟩
      exact ((Fintype.equivFinOfCardEq he).symm m).property
    · intro hj
      exact ⟨Fintype.equivFinOfCardEq he ⟨j,hj⟩,congrArg Subtype.val
        ((Fintype.equivFinOfCardEq he).symm_apply_apply ⟨j,hj⟩)⟩
  apply (z_marks29 t hc).mono
  intro z hz
  let U := Submodule.span ℂ (Set.range (wordY31 u z ∘ e))
  let S := U.comap (radialSpan28 z).mkQ
  have h₀ (l) (h : l ∉ Set.range t) : component28 z l (eval z ∘ u) ∈ S := by
    rw [ht] at h
    obtain ⟨j,rfl⟩ := (show l ∈ Set.range e from not_not.mp h)
    exact Submodule.mem_comap.mpr (Submodule.subset_span (Set.mem_range_self j))
  have h₁ := recover_omitted29 z t hz S (Submodule.le_comap_mkQ _ _) _ (hu z) h₀
  unfold wordSpanQ31
  rw [← word_span31]
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h₁ j

theorem meet_erase56 (u : KernelWord31 r a b c) (hu : WordKer31 u) :
    Contact.Generic (fun z => Erasures56 (wordSpanQ31 u z) (wordY31 u z) c) := by
  classical
  apply Contact.generic_forall
  intro I
  by_cases h : I.card≤c
  · have he : r-c ≤ Fintype.card ↥(Iᶜ) := by
      rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
      omega
    obtain ⟨f⟩ : Nonempty (Fin (r-c) ↪ ↥(Iᶜ)) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    let e := f.trans (Function.Embedding.subtype (fun i => i ∈ Iᶜ))
    apply (erased_span56 u hu e (by omega)).mono
    exact fun z hz _ => ⟨e,fun j => Finset.mem_compl.mp (f j).property,hz⟩
  · exact (max_rank28 (jac28 r a b c)).mono (fun _ _ hc => False.elim (h hc))

#print axioms meet_lift56
#print axioms meet_sym56
#print axioms meet_erase56
end
end RectangularH3.FortyEight

/-! A single generic square chart with the sharp corrected price.
In contrast to the forward flag, a common tangent direction is retained
in the chart, not assumed absent. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r H M w g j : ℕ}

structure Deep56 (a b c H M w g : ℕ) : Prop where
  positive : 0<M
  thick : 0<g
  depth : M+w=L a b
  dim : H+w+g=deficit a b c
  price : expected a b c*(a+b+c-2)+c*H+M*w <
      a*b*c+(expected a b c*M+H*w)
  chart : ∃ F : Eqns30 (expected a b c) a b c, Contact.Generic (fun z =>
    let S := LinearMap.ker (sectionMap28 z F)
    radialSpan28 z ≤ S ∧ finrank ℂ S=expected a b c+H ∧
      ∀ i, finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map S.mkQ)=w)

theorem inside_cost56 (u : KernelWord31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hd : finrank ℂ (wordSpace31 u z)=r+H)
    (hw : finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
      (wordSpace31 u z).mkQ)=w)
    (he : finrank ℂ (inside56 u z Finset.univ)=r+H+j) :
    j + finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
      (inside56 u z Finset.univ).mkQ)=w := by
  let A := wordSpace31 u z
  let B := inside56 u z Finset.univ
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  have h₀ : A ≤ B := by
    apply le_iInf
    intro l
    apply le_iInf
    exact fun _ => le_sup_left
  have h₁ : B ≤ A ⊔ T := by
    rw [show (A ⊔ T : Submodule ℂ _) = raised40 u z i from (raised_arm56 u z i).symm]
    exact iInf_le_of_le i (iInf_le_of_le (Finset.mem_univ _) le_rfl)
  have h₂ : (B ⊔ T : Submodule ℂ _) = A ⊔ T :=
    le_antisymm (sup_le h₁ le_sup_right) (sup_le_sup_right h₀ T)
  have h₃ := quotient_sum31 A T
  have h₄ := quotient_sum31 B T
  rw [h₂] at h₄
  change finrank ℂ A=r+H at hd
  change finrank ℂ B=r+H+j at he
  change finrank ℂ (T.map A.mkQ)=w at hw
  change j+finrank ℂ (T.map B.mkQ)=w
  omega

theorem sharp_shift56 {X Y u : ℕ} (he : H+c≤r) (hw : j+u=w)
    (hp : X+c*H+M*u < Y+(r*M+H*w)) :
    X+c*(H+j)+(M+j)*u < Y+(r*(M+j)+(H+j)*u) := by
  have h₀ := congrArg (fun t => H*t) hw
  linarith only [h₀,Nat.mul_le_mul_right j he,hp]

theorem reverse_charge56 (hs : Strict a b c) (hf : ¬SpanAt a b c)
    (hc : L a b≤c) : ∃ H M w g, Deep56 a b c H M w g := by
  obtain ⟨H,M,hv,hwin⟩ := charged_sharp36 hs hc hf
  let r := expected a b c
  let w := L a b-M
  obtain ⟨u,J,hu,hk,hmax,hj,hg,hjoint⟩ := hv
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := expected_pos_lt_product hs
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨G,d,hG⟩ := inside_chart56 u Finset.univ
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hT := Contact.generic_forall (fun i => transverse28 i x y (projected_room28 hs))
  have h₀ := ((((((hg.and hF).and (local_max34 F)).and (meet_sym56 u hu)).and
    (meet_erase56 u hk)).and (lift_open28 (radial_independent28 hr.2.le))).and hG)
  obtain ⟨z,hz₀,⟨hzT,hzJac⟩,hzj⟩ :=
    (h₀.and (((lift_open28 hT).and (max_rank28 (jac28 r a b c))).and hjoint)).nonempty
  obtain ⟨⟨⟨⟨⟨⟨hz,hzF⟩,hzM⟩,hsym⟩,herase⟩,hzr⟩,hzG⟩ := hz₀
  let S := wordSpanQ31 u z
  let T := tangentQ31 z
  let Y := wordY31 u z
  let j := finrank ℂ (meet56 S T Finset.univ)
  have hS : finrank ℂ S=H := (pair_ranks34 u z hzr hz.1).1
  have hY (i) : Y i ∈ S := by
    unfold S wordSpanQ31
    rw [← word_span31]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hw (i) : finrank ℂ ((T i).map S.mkQ) = w :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz.2.2 i)
  have hcw : w<c := hwin.2.2.2.2.2.2.1
  have ht := meet_price56 S T Y hY herase (strict_labels28 hs) hsym hz.2.1 hw hcw
  rw [hS] at ht
  change finrank ℂ (layer34 S T Y ⊤)+M*(w-j) ≤ r*M+H*w at ht
  have hcharge := layer_charge36 u hk hmax hj z hzr hzJac hzj hz.1 hzT (by omega) F hF hzF hS hzM
  have hne : jacImage28 z ≠ ⊤ := by
    intro h
    exact hf (actual_surjective28.mpr ⟨z,LinearMap.range_eq_top.mp h⟩)
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,← Nat.mul_assoc] at hl
  have h₂ := Nat.add_le_add_right hcharge (M*(w-j))
  rw [Nat.add_assoc (finrank ℂ (jacImage28 z))] at h₂
  have h₃ := h₂.trans_lt (Nat.add_lt_add_of_lt_of_le hl ht)
  have h₄ : d=r+H+j := by
    have hv := meet_lift56 u z Finset.univ
    rw [hz.1,hzG.2,Nat.add_comm] at hv
    exact hv.symm
  have h₅ := inside_cost56 u z ⟨0,hr.1⟩ hz.1 (hz.2.2 _) (hzG.2.trans h₄)
  have hjw : j+(w-j)=w := Nat.add_sub_of_le ((Nat.le_add_right _ _).trans h₅.le)
  have hm : 0<M := hwin.1.2.2.1
  have hm' : M≤L a b := hwin.1.2.2.2.2.1
  have hpos : H+w<deficit a b c := hwin.2.2.1
  refine ⟨H+j,M+j,w-j,deficit a b c-H-w,by omega,by omega,?_,by omega,
    sharp_shift56 hwin.2.1 hjw h₃,G,?_⟩
  · unfold w
    unfold w at hjw
    omega
  · apply (hg.and hG).mono
    rintro y ⟨hy,hyF,hyd⟩
    dsimp only
    rw [hyF]
    refine ⟨?_,(hyd.trans h₄).trans (Nat.add_assoc _ _ _),fun i => ?_⟩
    · apply le_iInf
      intro i
      apply le_iInf
      exact fun _ => (show radialSpan28 y≤wordSpace31 u y from le_sup_left).trans le_sup_left
    · have hx := inside_cost56 u y i hy.1 (hy.2.2 i) (hyd.trans h₄)
      exact Nat.add_left_cancel (hx.trans hjw.symm)

#print axioms inside_cost56
#print axioms sharp_shift56
#print axioms reverse_charge56
end
end RectangularH3.FortyEight
