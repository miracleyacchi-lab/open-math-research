import DuetU2.Count72

/-!
# 第8.43節：η = 0 の連立系 (72) の次元の上界（`count72`）

前向き（`fwd`）：区間 `j` の入力 `N Z_j` は先頭 `u_j` 座標にしかない。
後ろ向き（`bwd`）：最後の区間が零なら全区間が零（各区間の出力が零なら、入力の台の条件と
座標ごとの Vandermonde 系から区間全体が零）。
従って解は最後の区間の値で決まり、その空間の次元を座標ごとに数えると `u_S + l - (b_S + 1) v` 以下。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {k v w : ℕ}

section Local

variable (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
  (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)

include hα hα0 hαs hαs0 in
theorem fib_zero (c : Fin v) (ξ : Idx k v w → ℂ) (i0 r : ℕ)
    (hr : Fintype.card (Fib (k := k) hw c) ≤ r)
    (h : ∀ i, i0 ≤ i → i < i0 + r → ∑ a, ξ a * Arow hw α αs i c a = 0) :
    ∀ x : Fib hw c, ξ x.1 = 0 := by
  have := vrow_zero (fun x : Fib (k := k) hw c => nd α αs x.1) (nd_injective hw α hα αs hαs c)
    (fun x => nd_ne_zero α hα0 αs hαs0 x.1) i0 r hr (fun x : Fib hw c => ξ x.1)
    (fun i h1 h2 => by rw [← sum_Arow]; exact h i h1 h2)
  exact fun x => congrFun this x

include hα hα0 hαs hαs0 in
theorem fib_zero_unit (γ : Fin v → Fin (k + 1)) (c : Fin v) (ξ : Idx k v w → ℂ) (i0 r : ℕ)
    (hr : Fintype.card (Fib (k := k) hw c) ≤ r + 1) (hγ : ξ (Sum.inl (γ c, c)) = 0)
    (h : ∀ i, i0 ≤ i → i < i0 + r → ∑ a, ξ a * Arow hw α αs i c a = 0) :
    ∀ x : Fib hw c, ξ x.1 = 0 := by
  have := vrow_zero_unit (fun x : Fib (k := k) hw c => nd α αs x.1)
    (nd_injective hw α hα αs hαs c) (fun x => nd_ne_zero α hα0 αs hαs0 x.1) i0 r
    ⟨Sum.inl (γ c, c), rfl⟩ hr (fun x : Fib hw c => ξ x.1) hγ
    (fun i h1 h2 => by rw [← sum_Arow]; exact h i h1 h2)
  exact fun x => congrFun this x

end Local

theorem mod_tail {v w c : ℕ} (hw : w < v) (hc : c < v) (h : v - w ≤ c) : (c + w) % v = c + w - v := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem mod_head {v w c : ℕ} (h : c + w < v) : (c + w) % v = c + w := Nat.mod_eq_of_lt h

/-- **第8.41〜8.43節：η = 0 の連立系 (72) の次元。** -/
theorem count72 (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (hκ : ∀ j t, κ j t ≠ 0)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) :
    finrank ℂ (Sol72 S (Arow hw α αs) (Orow hw γ κ) b) ≤ u S + (k * v + w) - (b S + 1) * v := by
  classical
  have hv : 0 < v := by omega
  have hult : ∀ j, u j < v := by
    intro j; cases j with
    | zero => rw [hu0]; omega
    | succ j => rw [hus]; exact Nat.mod_lt _ hv
  have hcard := card_Fib (k := k) hw
  set Sol := Sol72 S (Arow hw α αs) (Orow hw γ κ) b with hSol
  -- 前向き
  have fwd : ∀ Z ∈ Sol, ∀ j (hj : j ≤ S) (c : Fin v), u j ≤ c →
      ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs 0 c a = 0 := by
    intro Z hZ j
    induction j with
    | zero => intro _ c _; exact sol72_init hZ c
    | succ j ih =>
      intro hj t ht
      have hlink := sol72_link hZ ⟨j, by omega⟩ t
      have e1 : (⟨j, by omega⟩ : Fin S).succ = (⟨j + 1, by omega⟩ : Fin (S + 1)) := rfl
      have e2 : Fin.castSucc (⟨j, by omega⟩ : Fin S) = (⟨j, by omega⟩ : Fin (S + 1)) := rfl
      rw [e1, e2, sum_Orow] at hlink
      rw [hlink]
      set c := (rot hw).symm t with hcdef
      have htc : t = rot hw c := ((rot hw).apply_symm_apply t).symm
      have hval := rot_val hw c
      rw [htc, hval] at ht
      suffices hz : ∀ x : Fib (k := k) hw c, Z (⟨j, by omega⟩, x.1) = 0 by
        rw [hz ⟨Sum.inl (γ c, c), rfl⟩, mul_zero]
      have hmid : ∀ i, 1 ≤ i → i ≤ b j →
          ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs i c a = 0 :=
        fun i h1 h2 => sol72_mid hZ ⟨j, by omega⟩ i h1 h2 c
      have hbj := hb j (by omega)
      have hus' := hus j
      have hcv := c.2
      have hujv := hult j
      by_cases hcar : v ≤ u j + w
      · rw [if_pos hcar] at hbj
        by_cases htail : v - w ≤ (c : ℕ)
        · have huc : u j ≤ (c : ℕ) := by
            rw [mod_tail hw hcv htail] at ht
            rw [hus', mod_tail hw hujv (by omega)] at ht
            omega
          exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 0 (k + 2)
            (by rw [hcard, if_pos htail]) (fun i _ hi => by
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · subst h0; exact ih (by omega) c huc
              · exact hmid i h0 (by omega))
        · exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 1 (k + 1)
            (by rw [hcard, if_neg htail]) (fun i h1 hi => hmid i h1 (by omega))
      · rw [if_neg hcar] at hbj
        by_cases htail : v - w ≤ (c : ℕ)
        · exfalso
          rw [mod_tail hw hcv htail, hus', mod_head (by omega)] at ht
          omega
        · have huc : u j ≤ (c : ℕ) := by
            rw [mod_head (by omega), hus', mod_head (by omega)] at ht
            omega
          exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 0 (k + 1)
            (by rw [hcard, if_neg htail]) (fun i _ hi => by
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · subst h0; exact ih (by omega) c huc
              · exact hmid i h0 (by omega))
  -- 後ろ向き
  have bwd : ∀ Z ∈ Sol, (∀ a, Z (Fin.last S, a) = 0) →
      ∀ m (hm : m ≤ S) a, Z (⟨S - m, by omega⟩, a) = 0 := by
    intro Z hZ hlast m
    induction m with
    | zero => intro _ a; exact hlast a
    | succ m ih =>
      intro hm a
      have hz1 : ∀ a, Z (⟨S - (m + 1) + 1, by omega⟩, a) = 0 := by
        intro a
        have h := ih (by omega) a
        have hfin : (⟨S - m, by omega⟩ : Fin (S + 1)) = ⟨S - (m + 1) + 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [hfin] at h; exact h
      set j := S - (m + 1) with hjdef
      have hout : ∀ c : Fin v, Z (⟨j, by omega⟩, Sum.inl (γ c, c)) = 0 := by
        intro c
        have hlink := sol72_link hZ ⟨j, by omega⟩ (rot hw c)
        have e1 : (⟨j, by omega⟩ : Fin S).succ = (⟨j + 1, by omega⟩ : Fin (S + 1)) := rfl
        have e2 : Fin.castSucc (⟨j, by omega⟩ : Fin S) = (⟨j, by omega⟩ : Fin (S + 1)) := rfl
        rw [e1, e2, sum_Orow, Equiv.symm_apply_apply] at hlink
        rw [sum_eq_zero (fun a _ => by rw [hz1 a, zero_mul])] at hlink
        exact (mul_eq_zero.mp hlink.symm).resolve_left (hκ _ _)
      have hbj := hb j (by omega)
      have hujv := hult j
      have key : ∀ c : Fin v, ∀ x : Fib (k := k) hw c, Z (⟨j, by omega⟩, x.1) = 0 := by
        intro c
        have hmid : ∀ i, 1 ≤ i → i ≤ b j →
            ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs i c a = 0 :=
          fun i h1 h2 => sol72_mid hZ ⟨j, by omega⟩ i h1 h2 c
        have hcv := c.2
        by_cases hcar : v ≤ u j + w
        · rw [if_pos hcar] at hbj
          by_cases htail : v - w ≤ (c : ℕ)
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 1 (k + 1)
              (by rw [hcard, if_pos htail]) (hout c) (fun i h1 hi => hmid i h1 (by omega))
          · exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 1 (k + 1)
              (by rw [hcard, if_neg htail]) (fun i h1 hi => hmid i h1 (by omega))
        · rw [if_neg hcar] at hbj
          by_cases htail : v - w ≤ (c : ℕ)
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 0 (k + 1)
              (by rw [hcard, if_pos htail]) (hout c) (fun i _ hi => by
                rcases Nat.eq_zero_or_pos i with h0 | h0
                · subst h0; exact fwd Z hZ j (by omega) c (by omega)
                · exact hmid i h0 (by omega))
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 1 k
              (by rw [hcard, if_neg htail]) (hout c) (fun i h1 hi => hmid i h1 (by omega))
      exact key (crd hw a) ⟨a, rfl⟩
  -- 最後の区間の空間
  set FR : Set (Idx k v w → ℂ) :=
    {r | ∃ c : Fin v, u S ≤ (c : ℕ) ∧ r = Arow hw α αs 0 c} ∪
    {r | ∃ (i : ℕ) (c : Fin v), 1 ≤ i ∧ i ≤ b S ∧ r = Arow hw α αs i c} ∪
    {r | ∃ t, r = Orow hw γ κ S t} with hFR
  have hmap : ∀ Z ∈ Sol, (fun a => Z (Fin.last S, a)) ∈ ann FR := by
    intro Z hZ r hr
    rcases hr with (⟨c, hc, rfl⟩ | ⟨i, c, h1, h2, rfl⟩) | ⟨t, rfl⟩
    · rw [dotProduct]; exact fwd Z hZ S le_rfl c hc
    · rw [dotProduct]; exact sol72_mid hZ (Fin.last S) i h1 h2 c
    · rw [dotProduct]; exact sol72_last hZ t
  let φ : Sol →ₗ[ℂ] ann FR :=
    { toFun := fun Z => ⟨fun a => Z.1 (Fin.last S, a), hmap Z.1 Z.2⟩
      map_add' := fun Z1 Z2 => by ext a; rfl
      map_smul' := fun c Z => by ext a; rfl }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ0
    have hlast : ∀ a, Z.1 (Fin.last S, a) = 0 := fun a => congrFun (congrArg Subtype.val hZ0) a
    ext ⟨j, a⟩
    have := bwd Z.1 Z.2 hlast (S - j) (by omega) a
    have hfin : (⟨S - (S - (j : ℕ)), by omega⟩ : Fin (S + 1)) = j := Fin.ext (by simp only; omega)
    rw [hfin] at this
    exact this
  have h1 : finrank ℂ Sol ≤ finrank ℂ (ann FR) := LinearMap.finrank_le_finrank_of_injective hφ
  -- 座標ごとに分ける
  set i0 : Fin v → ℕ := fun c => if u S ≤ (c : ℕ) then 0 else 1 with hi0
  set LR : (c : Fin v) → Set (Fib (k := k) hw c → ℂ) := fun c =>
    {r | ∃ i, i0 c ≤ i ∧ i ≤ b S ∧ r = vrow (fun x : Fib (k := k) hw c => nd α αs x.1) i} ∪
      {Pi.single (⟨Sum.inl (γ c, c), rfl⟩ : Fib (k := k) hw c) 1} with hLR
  have hloc : ∀ ξ ∈ ann FR, ∀ c, (fun x : Fib (k := k) hw c => ξ x.1) ∈ ann (LR c) := by
    intro ξ hξ c r hr
    rcases hr with ⟨i, hi1, hi2, rfl⟩ | hr
    · rw [dotProduct_comm, ← sum_Arow]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have hc : u S ≤ (c : ℕ) := by
          by_contra h; simp only [hi0, if_neg h] at hi1; omega
        have := hξ _ (Or.inl (Or.inl ⟨c, hc, rfl⟩))
        rwa [dotProduct] at this
      · have := hξ _ (Or.inl (Or.inr ⟨i, c, h0, hi2, rfl⟩))
        rwa [dotProduct] at this
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      have := hξ _ (Or.inr ⟨rot hw c, rfl⟩)
      rw [dotProduct, sum_Orow, Equiv.symm_apply_apply] at this
      have hz := (mul_eq_zero.mp this).resolve_left (hκ _ _)
      rw [dotProduct_single, mul_one]
      exact hz
  let ψ : ann FR →ₗ[ℂ] ((c : Fin v) → ann (LR c)) :=
    { toFun := fun ξ c => ⟨fun x => ξ.1 x.1, hloc ξ.1 ξ.2 c⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ0
    ext a
    have := congrArg (fun f => (f (crd hw a)).1 ⟨a, rfl⟩) hξ0
    exact this
  have h2 : finrank ℂ (ann FR) ≤ ∑ c, finrank ℂ (ann (LR c)) := by
    have := LinearMap.finrank_le_finrank_of_injective hψ
    rwa [Module.finrank_pi_fintype] at this
  -- 各座標の次元
  have h3 : ∀ c : Fin v, finrank ℂ (ann (LR c)) ≤
      Fintype.card (Fib (k := k) hw c) - (b S + 1 - i0 c + 1) := by
    intro c
    set m := Fintype.card (Fib (k := k) hw c)
    set e := b S + 1 - i0 c with he
    have hi0le : i0 c ≤ 1 := by simp only [hi0]; split_ifs <;> omega
    by_cases hem : m ≤ e
    · -- 解は零
      have hbot : ann (LR c) = ⊥ := by
        rw [eq_bot_iff]
        intro ξ hξ
        rw [Submodule.mem_bot]
        exact vrow_zero (fun x : Fib (k := k) hw c => nd α αs x.1) (nd_injective hw α hα αs hαs c)
          (fun x => nd_ne_zero α hα0 αs hαs0 x.1) (i0 c) m le_rfl ξ (fun i h1 h2 => by
            have := hξ (vrow _ i) (Or.inl ⟨i, h1, by omega, rfl⟩)
            rwa [dotProduct_comm] at this)
      rw [hbot, finrank_bot]; exact Nat.zero_le _
    · push Not at hem
      have hli := vrow_unit_li (fun x : Fib (k := k) hw c => nd α αs x.1)
        (nd_injective hw α hα αs hαs c) (fun x => nd_ne_zero α hα0 αs hαs0 x.1) (i0 c) e
        ⟨Sum.inl (γ c, c), rfl⟩ hem
      have hsub : Set.range (Option.elim' (Pi.single (⟨Sum.inl (γ c, c), rfl⟩ : Fib (k := k) hw c)
          (1 : ℂ)) (fun j : Fin e => vrow (fun x : Fib (k := k) hw c => nd α αs x.1) (i0 c + j)))
          ⊆ LR c := by
        rintro _ ⟨o, rfl⟩
        rcases o with _ | j
        · exact Or.inr rfl
        · exact Or.inl ⟨i0 c + j, by omega, by have := j.2; omega, rfl⟩
      have hspan : e + 1 ≤ finrank ℂ (span ℂ (LR c)) := by
        have := Submodule.finrank_mono (R := ℂ) (span_mono (R := ℂ) hsub)
        rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_fin] at this
        exact this
      exact finrank_ann_le (LR c) (e + 1) hspan
  calc finrank ℂ Sol ≤ finrank ℂ (ann FR) := h1
    _ ≤ ∑ c, finrank ℂ (ann (LR c)) := h2
    _ ≤ ∑ c : Fin v, (k + 1 + (if v - w ≤ (c : ℕ) then 1 else 0) -
          (b S + 1 - (if u S ≤ (c : ℕ) then 0 else 1) + 1)) := by
        refine sum_le_sum (fun c _ => ?_)
        have := h3 c
        rwa [hcard c] at this
    _ ≤ u S + (k * v + w) - (b S + 1) * v := sum72_bound k v w (u S) (b S) hw (hult S)

end RectangularH3.DuetU2
