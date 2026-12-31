import DuetU2.Generic

/-!
# 補題6.24（独立な代表元）

有限次元空間の部分空間 `U_i`（`i ∈ ι`、有限）について、各部分集合 `I` で `dim U(I) ≥ |I|`
（`U(I) = Σ_{i ∈ I} U_i`）なら、各 `U_i` から一つずつ一次独立なベクトルを選べる（`rado_linear`）。
証明は論文どおり個数に関する帰納法：
* 空でない真部分集合 `I` で等号なら、`I` の中で選び、`U(I)` による商で残りを選んで持ち上げる。
* そうでなければ、一つの `U_m` の非零元 `u` の張る直線で割り、残りを選んで持ち上げる。
第8.44節「独立な列を補う手順」、第8.48節、第8.59節（補題8.9）で使う。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {K : Type*} [Field K]

/-- 商写像による像の次元。 -/
theorem finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W S : Submodule K V) : finrank K (S.map W.mkQ) + finrank K W = finrank K ↥(S ⊔ W) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict S)
  rw [LinearMap.range_domRestrict] at h1
  have hker : LinearMap.ker (W.mkQ.domRestrict S) = W.comap S.subtype := by
    ext x; simp
  have h2 : finrank K ↥(W.comap S.subtype) = finrank K ↥(S ⊓ W) := by
    rw [← map_comap_subtype]
    exact ((Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq S W
  rw [hker, h2] at h1
  omega

/-- 商写像は有限上限と可換。 -/
theorem map_finset_sup {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') {ι : Type*} (s : Finset ι) (U : ι → Submodule K V) :
    (s.sup U).map f = s.sup (fun i => (U i).map f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, Submodule.map_sup, ih]

/-- 商による組み合わせ：部分空間 `W` の中の独立な族と、商で独立な族を並べると独立。 -/
theorem li_sum_of_quot {V : Type*} [AddCommGroup V] [Module K V] (W : Submodule K V)
    {ιA ιB : Type*} (vA : ιA → V) (hA : ∀ i, vA i ∈ W) (hAli : LinearIndependent K vA)
    (vB : ιB → V) (hB : LinearIndependent K (W.mkQ ∘ vB)) : LinearIndependent K (Sum.elim vA vB) := by
  let f : ιA → W := fun i => ⟨vA i, hA i⟩
  have hf : LinearIndependent K f := LinearIndependent.of_comp W.subtype hAli
  exact hf.sumElim_of_quotient vB hB

universe u v

/-- 帰納法の本体。 -/
theorem rado_aux : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ι : Type v) [Fintype ι] [DecidableEq ι], Fintype.card ι = n → ∀ U : ι → Submodule K V,
    (∀ I : Finset ι, I.card ≤ finrank K ↥(I.sup U)) →
    ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ LinearIndependent K w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ι _ _ hn U hU
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hn.trans h0)
    exact ⟨isEmptyElim, isEmptyElim, linearIndependent_empty_type⟩
  by_cases hex : ∃ I : Finset ι, I.Nonempty ∧ I ≠ Finset.univ ∧ finrank K ↥(I.sup U) = I.card
  · -- 等号の真部分集合がある場合
    obtain ⟨I, hIne, hIu, hIeq⟩ := hex
    let p : ι → Prop := fun i => i ∈ I
    have hcardI : Fintype.card {i // p i} = I.card := by simp [p]
    have hcardJ : Fintype.card {i // ¬ p i} = n - I.card := by
      rw [Fintype.card_subtype_compl, hcardI, hn]
    have hIlt : I.card < n := by
      rw [← hn, ← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIu)
    have hIpos : 0 < I.card := hIne.card_pos
    -- `I` の中で選ぶ
    obtain ⟨wA, hwA, hwAli⟩ := ih I.card hIlt V {i // p i} hcardI (fun i => U i) (fun J => by
      have := hU (J.map (Function.Embedding.subtype _))
      rwa [Finset.card_map, Finset.sup_map] at this)
    -- 商で残りを選ぶ
    set W := I.sup U
    obtain ⟨wB, hwB, hwBli⟩ := ih (n - I.card) (by omega) (V ⧸ W) {i // ¬ p i} hcardJ
      (fun j => (U j).map W.mkQ) (fun J => by
        set J' := J.map (Function.Embedding.subtype _)
        have hdisj : Disjoint I J' := by
          rw [Finset.disjoint_left]; intro i hi hi'
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi'
          exact j.2 hi
        have h1 := hU (I ∪ J')
        rw [Finset.card_union_of_disjoint hdisj, Finset.sup_union, show I.sup U = W from rfl] at h1
        have h2 := finrank_map_mkQ_add W (J'.sup U)
        have h3 : J.sup (fun j => (U j).map W.mkQ) = (J'.sup U).map W.mkQ := by
          rw [map_finset_sup, Finset.sup_map]; rfl
        rw [h3]
        have hc : J'.card = J.card := Finset.card_map _
        rw [sup_comm] at h2
        omega)
    choose wL hwL hwLeq using fun j => (Submodule.mem_map.mp (hwB j))
    refine ⟨Sum.elim wA wL ∘ (Equiv.sumCompl p).symm, fun i => ?_, ?_⟩
    · by_cases hi : p i
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_pos hi, Sum.elim_inl]
        exact hwA ⟨i, hi⟩
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_neg hi, Sum.elim_inr]
        exact hwL ⟨i, hi⟩
    · rw [linearIndependent_equiv]
      refine li_sum_of_quot W wA (fun i => Finset.le_sup (f := U) i.2 (hwA i)) hwAli wL ?_
      have : W.mkQ ∘ wL = wB := funext hwLeq
      rw [this]; exact hwBli
  · -- 余裕がある場合：一点の直線で割る
    push Not at hex
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (hn ▸ hpos)
    obtain ⟨m⟩ := hne
    have hm1 : 1 ≤ finrank K ↥(U m) := by
      have := hU {m}; simpa using this
    have hUm : U m ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hm1; omega
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUm
    set W := K ∙ x
    let p : ι → Prop := fun i => i = m
    have hcardJ : Fintype.card {i // ¬ p i} = n - 1 := by
      rw [Fintype.card_subtype_compl, hn]; simp [p]
    obtain ⟨wB, hwB, hwBli⟩ := ih (n - 1) (by omega) (V ⧸ W) {i // ¬ p i} hcardJ
      (fun j => (U j).map W.mkQ) (fun J => by
        rcases J.eq_empty_or_nonempty with hJ | hJ
        · simp [hJ]
        set J' := J.map (Function.Embedding.subtype _)
        have hJ'ne : J'.Nonempty := hJ.map
        have hJ'u : J' ≠ Finset.univ := by
          intro h
          have : m ∈ J' := h ▸ Finset.mem_univ m
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp this
          exact j.2 hj
        have h1 := hU J'
        have h1' := hex J' hJ'ne hJ'u
        have h2 := finrank_map_mkQ_add W (J'.sup U)
        have hW : finrank K ↥W = 1 := finrank_span_singleton hx0
        have h4 : finrank K ↥(J'.sup U) ≤ finrank K ↥(J'.sup U ⊔ W) :=
          Submodule.finrank_mono le_sup_left
        have h3 : J.sup (fun j => (U j).map W.mkQ) = (J'.sup U).map W.mkQ := by
          rw [map_finset_sup, Finset.sup_map]; rfl
        rw [h3]
        have hc : J'.card = J.card := Finset.card_map _
        have h5 : J'.card < finrank K ↥(J'.sup U) := lt_of_le_of_ne h1 (Ne.symm h1')
        omega)
    choose wL hwL hwLeq using fun j => (Submodule.mem_map.mp (hwB j))
    let wA : {i // p i} → V := fun _ => x
    refine ⟨Sum.elim wA wL ∘ (Equiv.sumCompl p).symm, fun i => ?_, ?_⟩
    · by_cases hi : p i
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_pos hi, Sum.elim_inl, wA]
        rw [show i = m from hi]; exact hxU
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_neg hi, Sum.elim_inr]
        exact hwL ⟨i, hi⟩
    · rw [linearIndependent_equiv]
      have : Unique {i // p i} := ⟨⟨⟨m, rfl⟩⟩, fun i => Subtype.ext i.2⟩
      refine li_sum_of_quot W wA (fun _ => Submodule.mem_span_singleton_self x)
        (linearIndependent_unique_iff.mpr hx0) wL ?_
      have : W.mkQ ∘ wL = wB := funext hwLeq
      rw [this]; exact hwBli

/-- **補題6.24（独立な代表元）。** -/
theorem rado_linear {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (U : ι → Submodule K V)
    (h : ∀ I : Finset ι, I.card ≤ finrank K ↥(I.sup U)) :
    ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ LinearIndependent K w :=
  rado_aux _ V ι rfl U h

end RectangularH3.DuetU2
