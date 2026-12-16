import ChartInverse28

/-! Independently of how a moving plane was produced, enough generic
    spanning marks can be chosen *after* that plane, uniformly on an
    open set. No independence of the plane and the marks is presumed. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
variable {s : ℕ}

theorem independent_open28 (M : Matrix I J (MvPolynomial σ ℂ)) (z : σ → ℂ)
    (hz : LinearIndependent ℂ (M.map (eval z)).col) :
    Contact.Generic (fun x : σ → ℂ => LinearIndependent ℂ (M.map (eval x)).col) := by
  apply (Gale.generic_rank_ge M z).mono
  intro x hx
  unfold Gale.rankC at hx
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,finrank_span_eq_card hz] at hx
  have h := (M.map (eval x)).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin,finrank_pi] at h
  have hker : LinearMap.ker (M.map (eval x)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact Matrix.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp hker)

omit [Fintype I] in
theorem choose_columns28 (V : Matrix I J ℂ)
    (h : s ≤ finrank ℂ (LinearMap.range V.mulVecLin)) :
    ∃ e : Fin s ↪ J, LinearIndependent ℂ (V.col ∘ e) := by
  classical
  obtain ⟨κ,g,hg,hs,hi⟩ := exists_linearIndependent' ℂ V.col
  let _ : Fintype κ := Fintype.ofInjective g hg
  rw [Matrix.range_mulVecLin,← hs,finrank_span_eq_card hi] at h
  obtain ⟨e⟩ : Nonempty (Fin s ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using h)
  exact ⟨e.trans ⟨g,hg⟩,hi.comp e e.injective⟩

theorem free_columns28 (M : Matrix I D (MvPolynomial σ ℂ))
    (Y : Matrix I J (MvPolynomial σ ℂ))
    (hy : Contact.Generic (fun z : σ → ℂ => Function.Surjective (Y.map (eval z)).mulVec))
    (hc : s + Fintype.card D ≤ Fintype.card I) :
    ∃ e : Fin s ↪ J, Contact.Generic (fun z : σ → ℂ =>
      LinearIndependent ℂ ((LinearMap.range (M.map (eval z)).mulVecLin).mkQ ∘
        (Y.map (eval z)).col ∘ e)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨_,F,hF⟩ := polynomial_charts28 M
  let A := F * Y
  obtain ⟨z,hs,hk⟩ := (hy.and hF).nonempty
  have hl : s ≤ finrank ℂ (LinearMap.range (A.map (eval z)).mulVecLin) := by
    have he : LinearMap.range (Y.map (eval z)).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hs
    unfold A
    rw [Matrix.map_mul,Matrix.mulVecLin_mul,LinearMap.range_comp,he,Submodule.map_top]
    have h := (F.map (eval z)).mulVecLin.finrank_range_add_finrank_ker
    rw [hk.2,finrank_pi] at h
    have h' := LinearMap.finrank_range_le (M.map (eval z)).mulVecLin
    rw [finrank_pi] at h'
    omega
  obtain ⟨e,he⟩ := choose_columns28 _ hl
  refine ⟨e,(hF.and (independent_open28 (A.submatrix id e) z he)).mono ?_⟩
  intro x hx
  let B := (F.map (eval x)).mulVecLin
  let Q := LinearMap.range (M.map (eval x)).mulVecLin
  let W := (Y.map (eval x)).col ∘ e
  have hli : LinearIndependent ℂ (B ∘ W) := by
    have heq : ((A.submatrix id e).map (eval x)).col = B ∘ W := by
      funext i j
      change (A.map (eval x)) j (e i) = B (W i) j
      unfold A
      rw [Matrix.map_mul]
      rfl
    rw [← heq]
    exact hx.2
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro d hd i
  have hm : ∑ j, d j • W j ∈ Q := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change Q.mkQ (∑ j, d j • W j) = 0
    simp only [map_sum,map_smul]
    exact hd
  have hm' : ∑ j, d j • W j ∈ LinearMap.ker B := hx.1.2.symm ▸ hm
  have hv := LinearMap.mem_ker.mp hm'
  rw [map_sum] at hv
  simp only [map_smul] at hv
  exact hli d hv i

#print axioms independent_open28
#print axioms choose_columns28
#print axioms free_columns28
end
end RectangularH3.FortyEight
