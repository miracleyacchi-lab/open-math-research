import DuetU2.SmallCore
import DuetU2.Coloring72
import DuetU2.Reindex72
import DuetU2.Arith85S
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 補題8.5 第二主張：P < 2l の場合（第8.39〜8.43節）

`lemma85_small`：`l < P < 2l`、`n = d + 1 < K`、(70) `min(K, ⌈Pn/l⌉) + 3 ≤ p` なら、
相異なる傾き `s`、速度、係数 `Y`、第三ベクトル `z`、`d` 次元の係数空間 `W` を選んで
(69) の族の張る次元を `min(Pn, Kl)` 以上にできる。

組み立て：`v = P - l`、`l = kv + w`、`K` を `min(K, ⌈Pn/l⌉)` に下げ（`family69_pad` で戻す）、
`s = K - n` 個の区間に長さ `b_j` を与える（`Arith85S`）。固有基底の (72) の評価（`w > 0` は
`eigen72_bound`、`w = 0` は `w0_bound`）を `Fin P` に付け替え（`eigen_fin`）、`ker N_e` の
`l` 個の独立なベクトルを第三ベクトルにして（`exists_zeta`）`small_core` を適用する。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

/-- `ker N` の `l` 個の独立なベクトル。 -/
theorem exists_zeta {P v l : ℕ} (Ne : Fin v → Fin P → ℂ) (hlP : l + v ≤ P) :
    ∃ ζ : Fin P → Fin l → ℂ, (∀ m c, ∑ h, Ne c h * ζ h m = 0) ∧
      (∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) := by
  classical
  let L : (Fin P → ℂ) →ₗ[ℂ] (Fin v → ℂ) := Matrix.mulVecLin (Matrix.of fun c h => Ne c h)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hr : finrank ℂ (LinearMap.range L) ≤ v := by
    have := Submodule.finrank_le (LinearMap.range L); simpa using this
  simp only [finrank_fin_fun] at hrk
  have hle : l ≤ finrank ℂ (LinearMap.ker L) := by omega
  set bK := Module.finBasis ℂ (LinearMap.ker L)
  let vec : Fin l → (Fin P → ℂ) := fun m => (bK (Fin.castLE hle m) : Fin P → ℂ)
  refine ⟨fun h m => vec m h, fun m c => ?_, fun y hy => ?_⟩
  · have hm := (bK (Fin.castLE hle m)).2
    rw [LinearMap.mem_ker] at hm
    exact congrFun hm c
  · have hli : LinearIndependent ℂ (fun m : Fin l => bK (Fin.castLE hle m)) :=
      bK.linearIndependent.comp _ (Fin.castLE_injective hle)
    rw [Fintype.linearIndependent_iff] at hli
    funext m
    refine hli y (Subtype.ext ?_) m
    funext h
    have := hy h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- 第二座標を `K' ≤ K` から `K` に零で延ばしても族の階数は下がらない。 -/
theorem family69_pad {p P K' K l : ℕ} (hp : p ≤ P) (hK : K' ≤ K) (s vv cc : Fin P → ℂ)
    (Y : Fin P → Fin K' → ℂ) (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)) :
    finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) ≤
      finrank ℂ (span ℂ (family69 (Kd := K) hp s vv cc
        (fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0) z W)) := by
  classical
  let padv : (Fin K' → ℂ) →ₗ[ℂ] (Fin K → ℂ) :=
    { toFun := fun y r => if hr : (r : ℕ) < K' then y ⟨r, hr⟩ else 0
      map_add' := fun a c => by
        funext r; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by
        funext r; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  let L : (Fin K' → Fin l → ℂ) →ₗ[ℂ] (Fin K → Fin l → ℂ) :=
    { toFun := fun T r m => if hr : (r : ℕ) < K' then T ⟨r, hr⟩ m else 0
      map_add' := fun a c => by
        funext r m; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by
        funext r m; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hL : Function.Injective L := by
    intro T T' h
    funext r m
    have := congrFun (congrFun h ⟨r, by omega⟩) m
    simpa [L, r.2] using this
  have hLt : ∀ y zz, L (tensor y zz) = tensor (padv y) zz := by
    intro y zz; funext r m; simp only [L, padv, LinearMap.coe_mk, AddHom.coe_mk, tensor]
    split_ifs <;> simp
  have hsub : L '' family69 hp s vv cc Y z W ⊆ family69 (Kd := K) hp s vv cc
      (fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0) z W := by
    rintro _ ⟨T, hT, rfl⟩
    rcases hT with ⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩
    · exact Or.inl ⟨h, by rw [hLt]; rfl⟩
    · refine Or.inr ⟨h, w, hw, ?_⟩
      rw [hLt, map_sum]
      simp only [map_smul]
      rfl
  calc finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
      = finrank ℂ ((span ℂ (family69 hp s vv cc Y z W)).map L) :=
        (Submodule.equivMapOfInjective L hL _).finrank_eq
    _ = finrank ℂ (span ℂ (L '' family69 hp s vv cc Y z W)) := by rw [Submodule.span_image]
    _ ≤ _ := Submodule.finrank_mono (span_mono hsub)

/-- 固有基底の (72) の評価を `Fin P` に付け替える。 -/
theorem eigen_fin {k v w P : ℕ} (hk : 1 ≤ k) (hw : w < v) (hP : (k + 1) * v + w = P)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) :
    ∃ (θ lam : Fin P → ℂ) (Ne : Fin v → Fin P → ℂ), (∀ h, θ h ^ 3 = 1) ∧ (∀ h, lam h ≠ 0) ∧
      finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
        (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ u S + (k * v + w) - (b S + 1) * v := by
  classical
  have hv : 0 < v := by omega
  have hcard : Fintype.card (Idx k v w) = P := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; rw [← hP]
  let e : Fin P ≃ Idx k v w := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin (k + 1) → ℂ := fun i => (((i : ℕ) + 1 : ℕ) : ℂ)
  have hα : Function.Injective α := fun i j h => by
    have h' : (((i : ℕ) + 1 : ℕ) : ℂ) = (((j : ℕ) + 1 : ℕ) : ℂ) := h
    have : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast h'
    exact Fin.ext (by omega)
  have hα0 : ∀ i, α i ≠ 0 := fun i => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let αs : ℂ := ((k + 2 : ℕ) : ℂ)
  have hαs : ∀ i, α i ≠ αs := fun i h => by
    have h' : (((i : ℕ) + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := h
    have : (i : ℕ) + 1 = k + 2 := by exact_mod_cast h'
    have := i.2; omega
  have hαs0 : αs ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · -- `w = 0`
    have hult : ∀ j, u j < v := by
      intro j; cases j with
      | zero => rw [hu0]; omega
      | succ j => rw [hus]; exact Nat.mod_lt _ hv
    have hbk : ∀ j, j < S → b j = k := fun j hj => by
      rw [hb j hj, if_neg (by have := hult j; omega)]; rfl
    refine ⟨fun h => thetaW0 ω (e h), fun h => nd α αs (e h), fun c h => NW0 hv c (e h),
      fun h => ?_, fun h => nd_ne_zero α hα0 αs hαs0 _, ?_⟩
    · show thetaW0 ω (e h) ^ 3 = 1
      generalize e h = a
      rcases a with ⟨i, c⟩ | c
      · simp only [thetaW0]
        split_ifs
        · exact hω.pow_eq_one
        · simp
      · exact c.elim0
    · refine le_trans (le_of_eq (finrank_sol72_reindex e
        (fun i c a => NW0 hv c a * nd α αs a ^ i)
        (fun j c a => NW0 hv c a * thetaW0 ω a * nd α αs a ^ b j) b)) ?_
      refine (w0_bound hv α hα hα0 αs hαs hαs0 ω (hω.ne_one (by norm_num)) S b hbk).trans ?_
      omega
  · -- `w > 0`
    obtain ⟨η, -, -, hbd⟩ := eigen72_bound hw α hα hα0 αs hαs hαs0 (gamC hk hw) (DeltaC hk hw ω)
      (pathCond_scI hk hw hw0 ω hω) S b u hu0 hus hb ∅
    refine ⟨fun h => DeltaC hk hw ω (e h), fun h => nd α αs (e h),
      fun c h => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c (e h),
      fun h => DeltaC_cube hk hw ω hω _, fun h => nd_ne_zero α hα0 αs hαs0 _, ?_⟩
    exact le_trans (le_of_eq (finrank_sol72_reindex e
      (fun i c a => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c a * nd α αs a ^ i)
      (fun j c a => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c a * DeltaC hk hw ω a * nd α αs a ^ b j)
      b)) hbd

/-- 天井の性質。 -/
theorem le_ceil_mul (x l : ℕ) (hl : 0 < l) : x ≤ (x + l - 1) / l * l := by
  have h1 := Nat.div_add_mod (x + l - 1) l
  have h2 := Nat.mod_lt (x + l - 1) hl
  rw [mul_comm]; omega

/-- **補題8.5 第二主張、P < 2l の場合。** -/
theorem lemma85_small {p P K l d : ℕ} (hp : p ≤ P) (hlP : l < P) (h2l : P < 2 * l)
    (hnK : d + 1 < K) (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  have hl : 0 < l := by omega
  set v := P - l with hvdef
  have hv : 0 < v := by omega
  have hvl : v < l := by omega
  have hPlv : P = l + v := by omega
  set k := l / v with hkdef
  set w := l % v with hwdef
  have hlkw : l = k * v + w := by rw [hkdef, hwdef, mul_comm]; exact (Nat.div_add_mod l v).symm
  have hk : 1 ≤ k := by rw [hkdef]; exact (Nat.le_div_iff_mul_le hv).mpr (by omega)
  have hw : w < v := Nat.mod_lt _ hv
  -- K を下げる
  set Kc := (P * (d + 1) + l - 1) / l with hKc
  set K' := min K Kc with hK'
  have hKc_gt : d + 1 < Kc := by
    have h1 : (d + 1 + 1) * l ≤ P * (d + 1) + l - 1 := by
      have : (l + 1) * (d + 1) ≤ P * (d + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : (d + 1 + 1) * l = l * (d + 1) + l := by ring
      have e2 : (l + 1) * (d + 1) = l * (d + 1) + (d + 1) := by ring
      omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hl).mpr h1)
  have hnK' : d + 1 < K' := lt_min hnK hKc_gt
  have hK'le : K' ≤ K := min_le_left _ _
  set S := K' - (d + 1) - 1 with hSdef
  have hd : S * l / v ≤ d := by
    have := floor_le_d (l := l) (v := v) (d := d) (K := K') hl hv hnK'
      (by rw [← hPlv]; exact min_le_right _ _)
    exact this
  set b := bseq l v d S with hbdef
  set u : ℕ → ℕ := fun j => j * w % v with hudef
  have hu0 : u 0 = 0 := by simp [hudef]
  have hus : ∀ j, u (j + 1) = (u j + w) % v := fun j => u_succ v w j
  have hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0 := fun j hj => bseq_lt hv hj
  have hbpos : ∀ j, j < S → 1 ≤ b j := fun j hj => by rw [hb j hj]; exact Nat.le_add_right_of_le hk
  obtain ⟨θ, lam, Ne, hθ, hlam, hB0⟩ := eigen_fin (P := P) hk hw (by rw [hPlv, hlkw]; ring) S b u hu0 hus hb
  obtain ⟨ζ, hζU, hζli⟩ := exists_zeta (l := l) Ne (by omega)
  set o := if S = 0 ∨ 1 ≤ b S then 2 else 3 with hodef
  have ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S) := by
    by_cases hc : S = 0 ∨ 1 ≤ b S
    · left; exact ⟨by simp [hodef, hc], hc⟩
    · right; push Not at hc; exact ⟨by simp [hodef, hc.1, hc.2], by omega, by omega⟩
  have hstart := startP_bseq l v d S hd
  have hKeq : K' = startP b S + b S + 2 := by rw [hstart]; omega
  have hKp : K' + 3 ≤ p := h70
  obtain ⟨s, vv, cc, Y, z, W, hs, hW, hrank⟩ := small_core hp hKeq hKp hbpos ho hθ hlam Ne hζU hζli
    _ hB0
  -- 係数空間の次元は d
  have hWd : cntP b S (Qm b S o) = d := by
    have hsum := sum_bseq l v d S hd
    rw [sum_range_succ] at hsum
    simp only [← hbdef] at hsum
    rcases ho with ⟨ho2, -⟩ | ⟨ho3, hb0, hS1⟩
    · rw [Qm, ho2, show startP b S + b S + 2 - 2 = startP b S + b S by omega,
        cntP_start S le_rfl (b S) le_rfl]
      exact hsum
    · obtain ⟨S', hS'⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
      have e1 : startP b S + b S + 2 - o = startP b S' + b S' := by
        rw [ho3, hb0, hS', startP_succ]; omega
      rw [Qm, e1, cntP_start S' (by omega) (b S') le_rfl, ← sum_range_succ, ← hS']
      rw [hb0] at hsum; omega
  -- B₀ = K' l - P n
  have hB0eq : u S + (k * v + w) - (b S + 1) * v = K' * l - P * (d + 1) := by
    have e1 : u S = S * (l % v) % v := rfl
    have e2 : k * v + w = l := hlkw.symm
    have e3 : K' = d + 1 + S + 1 := by omega
    rw [e1, e2, e3, hPlv]
    exact B0_eq l v d S hd
  rw [hB0eq] at hrank
  have hmin : min (K' * l) (P * (d + 1)) ≤ K' * l - (K' * l - P * (d + 1)) := by omega
  refine ⟨s, vv, cc, fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0, z, W, hs,
    by rw [hW, hWd], ?_⟩
  refine le_trans ?_ (family69_pad hp hK'le s vv cc Y z W)
  refine le_trans ?_ (hmin.trans hrank)
  -- `min (Pn) (Kl) ≤ min (K' l) (Pn)`
  rcases le_total K Kc with hKK | hKK
  · have : K' = K := min_eq_left hKK
    rw [this, min_comm]
  · have hK'c : K' = Kc := min_eq_right hKK
    have hceil : P * (d + 1) ≤ Kc * l := le_ceil_mul _ _ hl
    rw [hK'c]
    have : P * (d + 1) ≤ K * l := hceil.trans (Nat.mul_le_mul_right _ hKK)
    omega

end RectangularH3.DuetU2
