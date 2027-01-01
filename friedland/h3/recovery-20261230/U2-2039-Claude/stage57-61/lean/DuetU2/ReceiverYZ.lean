import DuetU2.Receiver

/-!
# 受け手ごとの条件を第二・第三ベクトルだけで述べる

`receiver_assembly` の商写像 `P_g, Q_g` を、点の第二・第三ベクトルから作る：
`P_g` は `span {y_t : blk t = g}` による商、`Q_g` は `span {z_t : blk t = g} ⊔ span {z_u : nxt (blk u) = g}`
による商（座標は商空間の基底）。すると受け手 `g` の条件は `C^b ⊗ C^c` の中で

  `{y_t ⊗ γ} ∪ {β ⊗ z_t} ∪ {通常列 y_α ⊗ z_α} ∪ {J の列 jvec ⊗ z_u}` が全体を張る

ことと同じになる（`receiver_yz`）。こうして全ての条件が、点のデータを成分とする行列の階数条件になり、
`exists_point_of_genericRankGE` で同時に課せる形になる。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

set_option linter.unusedSectionVars false

/-- 部分空間による商の座標行列。 -/
noncomputable def quotMat {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Matrix (Fin (finrank ℂ ((Fin n → ℂ) ⧸ U))) (Fin n) ℂ :=
  LinearMap.toMatrix' ((Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun.toLinearMap ∘ₗ U.mkQ)

theorem quotMat_mulVec {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    (quotMat U).mulVec v = (Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun (U.mkQ v) := by
  rw [quotMat, LinearMap.toMatrix'_mulVec]; rfl

theorem quotMat_mulVec_eq_zero {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    (quotMat U).mulVec v = 0 ↔ v ∈ U := by
  rw [quotMat_mulVec, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem quotMat_surjective {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Function.Surjective (quotMat U).mulVec := by
  intro x
  obtain ⟨q, rfl⟩ := (Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun.surjective x
  obtain ⟨v, rfl⟩ := U.mkQ_surjective q
  exact ⟨v, quotMat_mulVec U v⟩

/-- 一成分の商写像 `M ↦ P M Qᵀ`。 -/
def PQ {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ) :
    (Fin b → Fin c → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun M i j := ∑ x, ∑ y, P i x * Q j y * M x y
  map_add' _ _ := by funext i j; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem PQ_tens {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (β : Fin b → ℂ) (γ : Fin c → ℂ) : PQ P Q (tens β γ) = tens (P.mulVec β) (Q.mulVec γ) := by
  funext i j
  simp only [PQ, LinearMap.coe_mk, AddHom.coe_mk, tens, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem PQ_surjective {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec) :
    Function.Surjective (PQ P Q) := by
  intro X
  choose pv hpv using fun i : Fin k => hP (eu i)
  choose qv hqv using fun j : Fin l => hQ (eu j)
  refine ⟨∑ i, ∑ j, X i j • tens (pv i) (qv j), ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, PQ_tens, hpv, hqv]
  funext i' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens, eu]
  rw [sum_eq_single i' (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  rw [sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

@[simp] theorem tens_zero_left {k l : ℕ} (γ : Fin l → ℂ) : tens (0 : Fin k → ℂ) γ = 0 := by
  funext i j; simp [tens]

@[simp] theorem tens_zero_right {k l : ℕ} (β : Fin k → ℂ) : tens β (0 : Fin l → ℂ) = 0 := by
  funext i j; simp [tens]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- **受け手ごとの条件（第二・第三ベクトルだけで述べた版）。** -/
theorem receiver_yz {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (hF : ∀ u, span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∑ j, w j • y j ∈ span ℂ (y '' {t | blk t = nxt (blk u)}))
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hcomp : ∀ g, span ℂ ({x | ∃ t, blk t = g ∧ ∃ γ, x = tens (y t) γ} ∪
      {x | ∃ t, (blk t = g ∨ nxt (blk t) = g) ∧ ∃ β, x = tens β (z t)} ∪
      {x | ∃ k, g3 k = g ∧ x = tens (y (t3i k)) (z (t3i k))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let UY : Fin a → Submodule ℂ (Fin b → ℂ) := fun g => span ℂ (y '' {t | blk t = g})
  let UZ : Fin a → Submodule ℂ (Fin c → ℂ) := fun g =>
    span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g})
  refine receiver_assembly (K := fun g => finrank ℂ ((Fin b → ℂ) ⧸ UY g))
    (ℓ := fun g => finrank ℂ ((Fin c → ℂ) ⧸ UZ g)) hN blk nxt lc uo vsc dst y z
    (fun g => quotMat (UY g)) (fun g => quotMat (UZ g)) (fun g => quotMat_surjective _)
    (fun g y' h => (quotMat_mulVec_eq_zero _ _).mp h) (fun g z' h => (quotMat_mulVec_eq_zero _ _).mp h)
    hdist hdst hF Wsp hWb hWk t3i g3 (fun g => ?_)
  set L := PQ (quotMat (UY g)) (quotMat (UZ g))
  have hL : Function.Surjective L := PQ_surjective _ _ (quotMat_surjective _) (quotMat_surjective _)
  have hmap := congrArg (Submodule.map L) (hcomp g)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hL, Submodule.map_span] at hmap
  rw [eq_top_iff, ← hmap, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩
  · have : (quotMat (UY g)).mulVec (y t) = 0 :=
      (quotMat_mulVec_eq_zero _ _).mpr (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_left]; exact zero_mem _
  · have : (quotMat (UZ g)).mulVec (z t) = 0 := by
      rw [quotMat_mulVec_eq_zero]
      rcases ht with ht | ht
      · exact mem_sup_left (subset_span ⟨t, ht, rfl⟩)
      · exact mem_sup_right (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_right]; exact zero_mem _
  · simp only [L, PQ_tens]
    exact subset_span (Or.inl ⟨k, hk, rfl⟩)
  · simp only [L, PQ_tens]
    exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)

end RectangularH3.DuetU2
