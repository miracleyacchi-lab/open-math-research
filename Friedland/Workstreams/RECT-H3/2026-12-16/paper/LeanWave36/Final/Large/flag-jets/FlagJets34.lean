import LocalSections30
import WordMovement31

/-! Filter the derivative space by its target, retaining all local-plane
    conditions. No independence between the label planes is assumed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r n δ : ℕ}

def respects34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (D : V →ₗ[ℂ] (V ⧸ S)) : Prop :=
  ∀ i, ∀ x ∈ (T i ⊓ S : Submodule ℂ V), D x ∈ (T i).map S.mkQ

def layer34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V)
    (A : Submodule ℂ (V ⧸ S)) : Submodule ℂ (Fin r → V) where
  carrier := {v | (∀ i, v i ∈ T i) ∧ (∀ i, S.mkQ (v i) ∈ A) ∧
    ∃ D : V →ₗ[ℂ] (V ⧸ S), respects34 S T D ∧ ∀ i, D (Y i) = S.mkQ (v i)}
  zero_mem' := ⟨fun i => (T i).zero_mem,fun _ => by simp,0,fun _ _ _ => by simp,
    fun _ => (map_zero S.mkQ).symm⟩
  add_mem' := by
    rintro v u ⟨hv,av,D,hD,hd⟩ ⟨hu,au,E,hE,he⟩
    exact ⟨fun i => (T i).add_mem (hv i) (hu i),
      fun i => by rw [Pi.add_apply,map_add];exact A.add_mem (av i) (au i),
      D+E,fun i x hx => ((T i).map S.mkQ).add_mem (hD i x hx) (hE i x hx),
      fun i => by simp [hd,he]⟩
  smul_mem' := by
    rintro t v ⟨hv,av,D,hD,hd⟩
    exact ⟨fun i => (T i).smul_mem t (hv i),
      fun i => by rw [Pi.smul_apply,map_smul];exact A.smul_mem t (av i),
      t • D,fun i x hx => ((T i).map S.mkQ).smul_mem t (hD i x hx),
      fun i => by simp [hd]⟩

theorem base_layer34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V) :
    finrank ℂ (layer34 S T Y ⊥) ≤ ∑ i, finrank ℂ (T i ⊓ S : Submodule ℂ V) := by
  let W := layer34 S T Y ⊥
  have hm (v : W) (i) : v.val i ∈ (T i ⊓ S : Submodule ℂ V) :=
    ⟨v.property.1 i,(Submodule.Quotient.mk_eq_zero _).mp (v.property.2.1 i)⟩
  let g : W →ₗ[ℂ] (∀ i, ↥(T i ⊓ S : Submodule ℂ V)) := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp W.subtype).codRestrict _ (fun v => hm v i)
  have hinj : Function.Injective g := by
    intro u v he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_pi_fintype] at h

theorem layer_gain34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (Y : Fin r → V) (e : Fin n → Fin r)
    (hY : ∀ i, Y i ∈ S) (hgen : Submodule.span ℂ (Set.range (Y ∘ e)) = S)
    (P : Submodule ℂ V) (hp : P ≤ S) (A B : Submodule ℂ (V ⧸ S))
    (hD : ∀ D, respects34 S T D → P ≤ A.comap D)
    (hδ : ∀ j, finrank ℂ ((B ⊓ (T (e j)).map S.mkQ :
        Submodule ℂ (V ⧸ S)).map A.mkQ) ≤ δ) :
    finrank ℂ (layer34 S T Y B) ≤ finrank ℂ (layer34 S T Y A) +
      (finrank ℂ S - finrank ℂ P)*δ := by
  classical
  let q := P.mkQ ∘ Y ∘ e
  have hs : Submodule.span ℂ (Set.range q) = S.map P.mkQ := by
    rw [← hgen,Submodule.map_span,← Set.range_comp]
  obtain ⟨κ,t,ht,hb,hi⟩ := exists_linearIndependent' ℂ q
  let _ : Fintype κ := Fintype.ofInjective t ht
  rw [← hb] at hs
  have hk : Fintype.card κ = finrank ℂ S - finrank ℂ P := by
    have h := quotient_above28 S P hp
    rw [← hs,finrank_span_eq_card hi] at h
    omega
  let W := layer34 S T Y B
  let U := fun j => (B ⊓ (T (e (t j))).map S.mkQ : Submodule ℂ (V ⧸ S)).map A.mkQ
  let f : W →ₗ[ℂ] (∀ j, U j) := LinearMap.pi fun j =>
    ((A.mkQ.comp S.mkQ).comp ((LinearMap.proj (e (t j))).comp W.subtype)).codRestrict _
      (fun v => ⟨_,⟨v.property.2.1 _,⟨_,v.property.1 _,rfl⟩⟩,rfl⟩)
  have hR : finrank ℂ (LinearMap.range f) ≤ (finrank ℂ S - finrank ℂ P)*δ := by
    have h := (LinearMap.range f).finrank_le
    rw [finrank_pi_fintype] at h
    apply h.trans
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => hδ (t j))
    simp [hk]
  let K := LinearMap.ker f
  have h (v : K) : v.val.val ∈ layer34 S T Y A := by
    refine ⟨v.val.property.1,?_,v.val.property.2.2⟩
    obtain ⟨D,hd,he⟩ := v.val.property.2.2
    have hP : P ≤ LinearMap.ker (A.mkQ.comp D) := by
      intro x hx
      exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero A).mpr (hD D hd hx))
    let G := P.liftQ (A.mkQ.comp D) hP
    have hG : S.map P.mkQ ≤ LinearMap.ker G := by
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change A.mkQ (D (Y (e (t j)))) = 0
      rw [he]
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp v.property) j)
    intro i
    apply (Submodule.Quotient.mk_eq_zero A).mp
    rw [← he]
    exact LinearMap.mem_ker.mp (hG ⟨_,hY i,rfl⟩)
  let g := (W.subtype.comp K.subtype).codRestrict _ h
  have hg : Function.Injective g := by
    intro u v huv
    have hh := congrArg Subtype.val huv
    exact Subtype.ext (Subtype.ext hh)
  have hK := LinearMap.finrank_le_finrank_of_injective hg
  exact f.finrank_range_add_finrank_ker.ge.trans
    ((Nat.add_le_add hR hK).trans_eq (Nat.add_comm _ _))

#print axioms base_layer34
#print axioms layer_gain34
end
end RectangularH3.FortyEight

/-! A local tangent lift through any given point can be differentiated:
    the maximal-rank hypothesis concerns the local equation matrix,
    not a new maximal-rank hypothesis on the original Jacobian. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {r a b c H : ℕ}

def LocalMax34 (F : Eqns30 r a b c) (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∀ i, ∀ x : TripleMarks28 r a b c → ℂ,
    Gale.rankC ((localEq30 F i).map (eval x)) ≤ Gale.rankC ((localEq30 F i).map (eval z))

theorem local_max34 (F : Eqns30 r a b c) : Contact.Generic (LocalMax34 F) :=
  Contact.generic_forall fun i => max_rank28 (localEq30 F i)

theorem tangent_section34 (u : KernelWord31 r a b c) (F : Eqns30 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hm : LocalMax34 F z) (i : Fin r) (x : PairQ31 z) (hx : x ∈ wordPlane31 u z i) :
    ∃ v : KernelWord31 r a b c, sectionEq28 F (wordPoly31 v i) ∧ wordY31 v z i = x := by
  obtain ⟨⟨_,⟨⟨a₀,b₀⟩,rfl⟩,he⟩,hs⟩ := hx
  let Q := radialSpan28 z
  have h : pairMap28 (z ∘ Sum.inl) i (a₀,b₀) ∈
      ((wordSpace31 u z).map Q.mkQ).comap Q.mkQ := by
    apply Submodule.mem_comap.mpr
    rw [he]
    exact hs
  rw [Submodule.comap_map_mkQ,sup_of_le_right
    (show Q ≤ wordSpace31 u z from le_sup_left)] at h
  have h₀ : ((localEq30 F i).map (eval z)).mulVec (Sum.elim a₀ b₀) = 0 := by
    rw [local_equation30,← LinearMap.mem_ker,hz]
    exact h
  obtain ⟨w,hw,hker⟩ := section_at_max28 _ z (hm i) _ h₀
  let v : KernelWord31 r a b c := fun s =>
    s.2.elim (w ∘ Sum.inl) (Sum.elim (w ∘ Sum.inr) 0)
  have hv (y : TripleMarks28 r a b c → ℂ) : eval y ∘ v = packLocal30 r c (eval y ∘ w) := by
    funext s
    rcases s with ⟨j,k|l|t⟩ <;> simp [v,packLocal30]
  refine ⟨v,?_,?_⟩
  · apply section_generic28
    apply hker.mono
    intro y hy
    rw [word_value31,hv,LinearMap.mem_ker,← local_equation30]
    exact hy
  · unfold wordY31
    rw [hv,hw]
    exact he

theorem layer_word34 (u : KernelWord31 r a b c)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hm : LocalMax34 F z) (t : Fin r) (k : Fin c) :
    (fun i => (radialSpan28 z).mkQ (component28 z i (wordJet31 u z t k))) ∈
      layer34 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) ⊤ := by
  let d : TripleMarks28 r a b c := .inr (t,k)
  have hR (i) : sectionEq28 F (radPoly31 a b c i) := by
    apply section_generic28
    apply hF.mono
    intro x hx
    rw [hx,rad_value31]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  have hX (i) : sectionEq28 F (wordPoly31 u i) := by
    apply section_generic28
    apply hF.mono
    intro x hx
    rw [hx,word_value31]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))
  have hr : radialSpan28 z ≤ LinearMap.ker (-sectionDeriv28 z d F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.neg_apply,← rad_value31 z i,section_equations28 _ _ _ _ (hR i)]
    have he : sectionJet28 z d (radPoly31 a b c i) = 0 := by
      funext y x
      simp [sectionJet28,radPoly31,d]
    rw [he,map_zero,neg_zero]
  obtain ⟨D,hD⟩ := word_descent31 _ _ _ _ hz.symm hr
  refine ⟨fun i => ⟨_,in_tangent30 _ _ _,rfl⟩,fun _ => Submodule.mem_top,D,?_,?_⟩
  · intro i x hx
    obtain ⟨v,hv,rfl⟩ := tangent_section34 u F z hz hm i x hx
    refine ⟨_,⟨_,in_tangent30 z i (wordJet31 v z t k),rfl⟩,?_⟩
    symm
    apply hD
    rw [LinearMap.neg_apply,← word_value31 v z i,section_equations28 _ _ _ _ hv,
      word_jet_value31,map_neg]
  intro i
  apply hD
  rw [LinearMap.neg_apply,← word_value31 u z i,section_equations28 _ _ _ _ (hX i),
    word_jet_value31,map_neg]

theorem layer_point34 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hH : 0 < H) (hd : finrank ℂ (wordSpanQ31 u z) = H)
    (hm : LocalMax34 F z) :
    c*H < finrank ℂ (layer34 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) ⊤) := by
  let S := wordSpanQ31 u z
  let Y := wordY31 u z
  let W := layer34 S (tangentQ31 z) Y ⊤
  let A := (combine31 z).domRestrict W
  have hmY : Y ∈ W := by
    refine ⟨fun i => ⟨_,in_tangent30 _ _ _,rfl⟩,fun _ => Submodule.mem_top,0,?_,?_⟩
    · exact fun _ _ _ => Submodule.zero_mem _
    · intro i
      symm
      exact (Submodule.Quotient.mk_eq_zero S).mpr
        (by unfold S wordSpanQ31;rw [← word_span31];exact Submodule.subset_span (Set.mem_range_self i))
  have hker : LinearMap.ker A ≠ ⊥ := by
    intro he
    have h : (⟨Y,hmY⟩ : W) ∈ LinearMap.ker A := LinearMap.mem_ker.mpr (combine_word31 u hu z)
    rw [he,Submodule.mem_bot] at h
    have hy : wordY31 u z = 0 := congrArg Subtype.val h
    have hv : wordSpanQ31 u z = ⊥ := by
      unfold wordSpanQ31
      rw [← word_span31,hy]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.zero_mem _
    rw [hv,finrank_bot] at hd
    omega
  have hk : 0 < finrank ℂ (LinearMap.ker A) := Nat.pos_of_ne_zero
    (fun he => hker (Submodule.finrank_eq_zero.mp he))
  have hr : c*H ≤ finrank ℂ (LinearMap.range A) := by
    apply word_targets31 S Y (word_span31 u z) hd
    intro i k
    exact ⟨⟨_,layer_word34 u F hF z hz hm i k⟩,
      combine_slice31 z _ k _ (derived_jac31 u hu z i k)⟩
  have h := A.finrank_range_add_finrank_ker
  exact (hr.trans_lt (Nat.lt_add_of_pos_right hk)).trans_eq h

#print axioms local_max34
#print axioms tangent_section34
#print axioms layer_word34
#print axioms layer_point34
end
end RectangularH3.FortyEight
