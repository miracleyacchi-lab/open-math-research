import DuetU2.Rado

/-!
# 第8.44節「独立な列を補う手順」と系6.27

* `li_pick`（系6.27）：各 `span D_α` から独立なベクトルを選べるなら、`D_α` 自身からも選べる。
* `fill_slots`（補題8.9 の証明の核）：部分空間 `S` と、点ごとの候補集合 `D_α` について、
  全ての部分集合 `I` で `|I| ≤ dim((S + U(I))/S) + e` なら、各点から一つずつ選んだベクトルは
  `S` を法として `|A| - e` 次元以上を張る。論文の「一時的に補助空間を直和し、補題6.24 を適用して
  補助成分を捨てる」議論。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {K : Type*} [Field K]

/-- **系6.27。** -/
theorem li_pick {V : Type*} [AddCommGroup V] [Module K V] {A : Type*} [Fintype A] [DecidableEq A]
    (D : A → Set V) (u : A → V) (hu : ∀ α, u α ∈ span K (D α)) (hli : LinearIndependent K u) :
    ∃ d : A → V, (∀ α, d α ∈ D α) ∧ LinearIndependent K d := by
  classical
  suffices h : ∀ T : Finset A, ∃ d : A → V, (∀ α ∈ T, d α ∈ D α) ∧ (∀ α ∉ T, d α = u α) ∧
      LinearIndependent K d by
    obtain ⟨d, h1, -, h3⟩ := h Finset.univ
    exact ⟨d, fun α => h1 α (Finset.mem_univ α), h3⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨u, by simp, fun _ _ => rfl, hli⟩
  | insert β T hβ ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    let e := Equiv.optionSubtypeNe β
    -- `d` を `Option` の形に
    have hd : LinearIndependent K (fun o => Option.casesOn' o (d β) (fun a : {a // a ≠ β} => d a)) := by
      have := (linearIndependent_equiv e).mpr h3
      convert this using 1
      funext o; cases o <;> rfl
    obtain ⟨hdo, hdβ⟩ := linearIndependent_option'.mp hd
    -- `D β` の中に、他の張る空間に入らない元がある
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D β, x ∉ span K (Set.range fun a : {a // a ≠ β} => d a) := by
      by_contra! hall
      apply hdβ
      have : span K (D β) ≤ span K (Set.range fun a : {a // a ≠ β} => d a) := span_le.mpr hall
      rw [h2 β hβ]
      exact this (hu β)
    refine ⟨Function.update d β x, fun α hα => ?_, fun α hα => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hα with rfl | hα
      · simp [hxD]
      · have : α ≠ β := fun h => hβ (h ▸ hα)
        rw [Function.update_of_ne this]; exact h1 α hα
    · have : α ≠ β := fun h => hα (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne this]; exact h2 α (fun h => hα (Finset.mem_insert_of_mem h))
    · have hnew : LinearIndependent K
          (fun o => Option.casesOn' o x (fun a : {a // a ≠ β} => d a)) :=
        linearIndependent_option'.mpr ⟨hdo, hx⟩
      rw [← linearIndependent_equiv e]
      convert hnew using 1
      funext o
      cases o with
      | none => simp [e, Equiv.optionSubtypeNe]
      | some a => simp [e, Equiv.optionSubtypeNe, Function.update_of_ne a.2]

/-- 互いに交わらない二つの部分空間の和の次元。 -/
theorem finrank_sup_of_disjoint {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X Y : Submodule K V) (h : Disjoint X Y) : finrank K ↥(X ⊔ Y) = finrank K X + finrank K Y := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [h.eq_bot, finrank_bot] at this
  omega

/-- **補題8.9 の証明の核（不足のある独立な代表）。** -/
theorem fill_slots {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Submodule K V) {A : Type*} [Fintype A] [DecidableEq A] (D : A → Set V)
    (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I : Finset A, I.card ≤ finrank K ↥((I.sup fun α => span K (D α)).map S.mkQ) + e) :
    ∃ d : A → V, (∀ α, d α ∈ D α) ∧
      Fintype.card A ≤ finrank K ↥((span K (Set.range d)).map S.mkQ) + e := by
  classical
  -- 補助空間との直積
  let E := Fin e → K
  let V' := (V ⧸ S) × E
  let iL : (V ⧸ S) →ₗ[K] V' := LinearMap.inl K _ _
  let iR : E →ₗ[K] V' := LinearMap.inr K _ _
  let T : Submodule K V' := LinearMap.range iR
  have hT : finrank K T = e := by
    rw [LinearMap.finrank_range_of_inj (LinearMap.inr_injective)]; simp [E]
  let Ub : A → Submodule K (V ⧸ S) := fun α => (span K (D α)).map S.mkQ
  let U' : A → Submodule K V' := fun α => (Ub α).map iL ⊔ T
  have hdisj : ∀ X : Submodule K (V ⧸ S), Disjoint (X.map iL) T := by
    intro X
    rw [Submodule.disjoint_def]
    rintro v ⟨x, -, rfl⟩ ⟨y, hy⟩
    have hx : x = 0 := by
      have := congrArg Prod.fst hy
      exact this.symm
    simp [hx]
  have hmapfr : ∀ X : Submodule K (V ⧸ S), finrank K ↥(X.map iL) = finrank K X := fun X =>
    (Submodule.equivMapOfInjective iL LinearMap.inl_injective X).finrank_eq.symm
  -- Rado の条件
  obtain ⟨u, hu, hli⟩ := rado_linear U' (fun I => by
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    · have hsup : I.sup U' = (I.sup Ub).map iL ⊔ T := by
        induction hI using Finset.Nonempty.cons_induction with
        | singleton a => simp [U']
        | cons a s ha hs ih =>
          rw [Finset.sup_cons, Finset.sup_cons, ih, Submodule.map_sup]
          simp only [U']
          rw [sup_sup_sup_comm, sup_idem]
      rw [hsup, finrank_sup_of_disjoint _ _ (hdisj _), hmapfr, hT]
      have h1 := hcond I
      have h2 : I.sup Ub = (I.sup fun α => span K (D α)).map S.mkQ := by
        rw [map_finset_sup]
      rw [h2]; exact h1)
  -- 候補集合から選ぶ
  let D' : A → Set V' := fun α => (iL ∘ S.mkQ) '' D α ∪ iR '' Set.range (Pi.basisFun K (Fin e))
  have hspan : ∀ α, U' α ≤ span K (D' α) := by
    intro α
    apply sup_le
    · show ((span K (D α)).map S.mkQ).map iL ≤ _
      rw [Submodule.map_span, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact subset_span (Or.inl ⟨x, hx, rfl⟩)
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ span K (Set.range (Pi.basisFun K (Fin e))) := by
        rw [(Pi.basisFun K (Fin e)).span_eq]; exact mem_top
      have : span K (Set.range (Pi.basisFun K (Fin e))) ≤
          (span K (D' α)).comap iR := by
        rw [span_le]; rintro _ ⟨i, rfl⟩
        exact subset_span (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
      exact this hv
  obtain ⟨d', hd', hli'⟩ := li_pick D' u (fun α => hspan α (hu α)) hli
  -- 分類：左の候補から選ばれた点
  have hcases : ∀ α, (∃ x ∈ D α, d' α = iL (S.mkQ x)) ∨ d' α ∈ T := by
    intro α
    rcases hd' α with ⟨x, hx, h⟩ | ⟨v, -, h⟩
    · exact Or.inl ⟨x, hx, h.symm⟩
    · exact Or.inr ⟨v, h⟩
  choose dl hdl using fun α => (hD α)
  let d : A → V := fun α => if h : ∃ x ∈ D α, d' α = iL (S.mkQ x) then h.choose else dl α
  refine ⟨d, fun α => ?_, ?_⟩
  · simp only [d]; split_ifs with h
    · exact h.choose_spec.1
    · exact hdl α
  -- 次元の評価
  let P1 := {α // ∃ x ∈ D α, d' α = iL (S.mkQ x)}
  let P2 := {α // ¬ ∃ x ∈ D α, d' α = iL (S.mkQ x)}
  have hc : Fintype.card A = Fintype.card P1 + Fintype.card P2 := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _)]
  -- `P2` は `T` の中の独立な族
  have hP2 : Fintype.card P2 ≤ e := by
    have hmem : ∀ a : P2, d' a ∈ T := fun a => (hcases a).resolve_left a.2
    let f : P2 → T := fun a => ⟨d' a, hmem a⟩
    have hf : LinearIndependent K f :=
      LinearIndependent.of_comp T.subtype (hli'.comp _ Subtype.val_injective)
    have := hf.fintype_card_le_finrank
    rwa [hT] at this
  -- `P1` の像は商で独立
  have hP1 : Fintype.card P1 ≤ finrank K ↥((span K (Set.range d)).map S.mkQ) := by
    have heq : ∀ a : P1, d' a = iL (S.mkQ (d a)) := by
      intro a
      simp only [d, dif_pos a.2]
      exact a.2.choose_spec.2
    have hli1 : LinearIndependent K (fun a : P1 => S.mkQ (d a)) := by
      have h1 : LinearIndependent K (fun a : P1 => d' a) := hli'.comp _ Subtype.val_injective
      have h2 : (fun a : P1 => d' a) = iL ∘ (fun a : P1 => S.mkQ (d a)) := funext heq
      rw [h2] at h1
      exact LinearIndependent.of_comp iL h1
    have hle : span K (Set.range fun a : P1 => S.mkQ (d a)) ≤ (span K (Set.range d)).map S.mkQ := by
      rw [span_le]; rintro _ ⟨a, rfl⟩
      exact ⟨d a, subset_span ⟨a, rfl⟩, rfl⟩
    calc Fintype.card P1 = finrank K ↥(span K (Set.range fun a : P1 => S.mkQ (d a))) :=
          (finrank_span_eq_card hli1).symm
      _ ≤ _ := Submodule.finrank_mono hle
  omega

end RectangularH3.DuetU2
