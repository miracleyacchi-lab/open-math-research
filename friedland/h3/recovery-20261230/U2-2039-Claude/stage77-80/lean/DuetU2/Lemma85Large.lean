import DuetU2.Large85B
import DuetU2.GoodBeta

/-!
# 補題8.5 の第二主張（P ≥ 2l の場合）

第24版第8.38節：`P ≥ 2l` で `p ≥ min(K, ⌈Pn/l⌉) + 3` なら (69) の列族の一般の階数は
`min(Pn, Kl)`。ここでは下界（具体的な点で張る空間の次元が `min(Pn, Kl)` 以上）を、
仮定 `p ≥ min(K, ⌈Pn/l⌉) + 2` の下で示す（論文の (70) より 1 弱い仮定で足りる）。
`P ≤ l` や `K ≤ n` の制限、追加点が高々一つという制限も不要。上界 `min(Pn, Kl)` は
列の本数と空間の次元から明らか。

* 傾き `s_h`：第8.26節の `J(T)` の行列式の根（`exists_good_beta`）。第三ベクトル：その左核。
* 速度 `v_h = s_h^u`、対角の比は微分値 `u s_h^{u-1}`。
* `W`：差商区間の末尾の指数での係数抽出 `w_{a_m}` に、未使用の指数のものを足して `d` 本。
* 区間の数 `nI = min(n, ⌈Kl/P⌉)`。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix Module Submodule

theorem lemma85_large {p P K l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p) (hl : 0 < l)
    (h2l : 2 * l ≤ P) (h70 : min K ((P * (d + 1) + l - 1) / l) + 2 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  -- 退化した場合
  by_cases hK : K = 0
  · subst hK
    obtain ⟨s, vv, cc, Y, z, W, hs, -, hW, -, -⟩ := lemma85_first_lower (F := ℂ) (Kd := 0) (l := l)
      hp hdp
    exact ⟨s, vv, cc, Y, z, W, hs, hW, by simp⟩
  -- P = q l + v
  obtain ⟨q, v, hv, rfl⟩ : ∃ q v, v < l ∧ P = q * l + v :=
    ⟨P / l, P % l, Nat.mod_lt _ hl, by rw [mul_comm]; exact (Nat.div_add_mod P l).symm⟩
  have hq : 2 ≤ q := by
    by_contra h
    have : q * l ≤ 1 * l := Nat.mul_le_mul_right l (by omega)
    omega
  set P := q * l + v with hPdef
  have hP : 0 < P := by
    have : 2 * l ≤ q * l := Nat.mul_le_mul_right l hq
    omega
  have hKl : 1 ≤ K * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hK (by omega))
  -- 区間の数
  set c := (K * l + P - 1) / P with hcdef
  have hc1 : c * P ≤ K * l + P - 1 := Nat.div_mul_le_self _ _
  have hc2 : K * l ≤ c * P := by
    have h1 := Nat.div_add_mod (K * l + P - 1) P
    have h2 := Nat.mod_lt (K * l + P - 1) hP
    rw [← hcdef] at h1
    have h3 : P * c = c * P := Nat.mul_comm _ _
    omega
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, zero_mul] at hc2; omega
    · exact h
  set nI := min (d + 1) c with hnIdef
  have hnI : 1 ≤ nI := le_min (by omega) hcpos
  have hnIc : nI ≤ c := min_le_right _ _
  have hnId : nI ≤ d + 1 := min_le_left _ _
  have hnIK : (nI - 1) * P < K * l := by
    have h1 : (nI - 1) * P ≤ (c - 1) * P := Nat.mul_le_mul_right P (by omega)
    have h2 : (c - 1) * P = c * P - P := Nat.sub_one_mul c P
    omega
  have hbud : min K ((nI * P + l - 1) / l) + 2 ≤ p := by
    have h1 : nI * P ≤ P * (d + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left P hnId
    have h2 : (nI * P + l - 1) / l ≤ (P * (d + 1) + l - 1) / l := Nat.div_le_div_right (by omega)
    have h3 : min K ((nI * P + l - 1) / l) ≤ min K ((P * (d + 1) + l - 1) / l) :=
      min_le_min le_rfl h2
    omega
  -- J(T) の根と左核
  have he : ∀ j : Fin l, 1 ≤ stripExp l v q j := by
    intro j; unfold stripExp; split_ifs <;> omega
  obtain ⟨β, hβ, U, hU, c0, hc0, hdet, ζU, hζ, hker⟩ :=
    exists_good_beta (shiftPerm l v hv) (stripExp l v q) he
  rw [sum_stripExp hv] at hU
  let σ : Fin P ≃ U := (U.equivFin.trans (finCongr hU)).symm
  let t : Fin P → ℂ := fun h => (σ h : ℂ)
  have ht : Function.Injective t := fun a b hab => σ.injective (Subtype.ext hab)
  have hdet' : (Jmat l v q hv β).det = C c0 * ∏ h, (Polynomial.X - C (t h)) := by
    rw [Jmat, hdet]
    congr 1
    exact (Fintype.prod_equiv σ _ _ (fun h => rfl)).symm
  have ht0 : ∀ h, t h ≠ 0 := by
    intro h0 hz
    have h1 : ((Jmat l v q hv β).det).eval 0 = 1 := by
      have := (Polynomial.evalRingHom (0 : ℂ)).map_det (Jmat l v q hv β)
      rw [coe_evalRingHom] at this
      rw [this]
      have hm : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix (Jmat l v q hv β) = 1 := by
        rw [RingHom.mapMatrix_apply, coe_evalRingHom]
        exact strip_eval_zero _ β _ he
      rw [hm, det_one]
    rw [hdet', eval_mul, eval_prod, prod_eq_zero (mem_univ h0) (by simp [hz])] at h1
    simp at h1
  obtain ⟨s, vv, cc, Y, z, W, hs, hW, hrank⟩ := large_core (K := K) (d := d) hv hq hp hnI hnIK hbud
    (by omega) (by omega) β hβ t ht ht0 c0 hc0 hdet' (fun h => ζU (σ h)) (fun h => hζ (σ h))
    (fun h x hx => hker (σ h) x hx)
  refine ⟨s, vv, cc, Y, z, W, hs, hW, le_trans ?_ hrank⟩
  rcases le_total (d + 1) c with h | h
  · have : nI = d + 1 := min_eq_left h
    rw [this, mul_comm, min_comm]
  · have : nI = c := min_eq_right h
    rw [this]
    exact le_min (min_le_right _ _) (le_trans (min_le_right _ _) hc2)

end RectangularH3.DuetU2
