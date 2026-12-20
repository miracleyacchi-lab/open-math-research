import SixOneActualOrdinary143
import SixOneSourceOnlyRawMinor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module
open scoped BigOperators
noncomputable section

theorem sourceOrdinary_rank_growth {I J : Type*} [Fintype I] [Fintype J]
    (W : Submodule ℂ (I × J → ℂ)) (n : ℕ) :
    ∃ xs : List ((I → ℂ) × (J → ℂ)), xs.length = n ∧
      min (finrank ℂ (I × J → ℂ)) (finrank ℂ W + n) ≤ finrank ℂ
        ((W ⊔ Submodule.span ℂ {v | ∃ x ∈ xs, v = (fun p : I×J => x.1 p.1 * x.2 p.2)}) :
          Submodule ℂ (I × J → ℂ)) := by
  classical
  induction n generalizing W with
  | zero =>
    refine ⟨[],rfl,?_⟩
    have h : W ≤ W ⊔ Submodule.span ℂ {v | ∃ x ∈ ([] : List ((I → ℂ) × (J → ℂ))),
        v = (fun p : I×J => x.1 p.1 * x.2 p.2)} := le_sup_left
    exact (Nat.min_le_right _ _).trans (by simpa using Submodule.finrank_mono h)
  | succ n ih =>
    by_cases ht : W = ⊤
    · refine ⟨List.replicate (n+1) (0,0), by simp,?_⟩
      rw [ht,top_sup_eq,finrank_top]
      exact Nat.min_le_left _ _
    · obtain ⟨y,z,hz⟩ := sixActualOrdinaryOutside143 W ht
      let v : I × J → ℂ := fun p => y p.1 * z p.2
      let W₁ := W ⊔ Submodule.span ℂ {v}
      have hv : v ∈ W₁ :=
        (show Submodule.span ℂ {v} ≤ W₁ from le_sup_right) (Submodule.subset_span (by simp))
      have hstrict : W < W₁ := lt_of_le_of_ne le_sup_left (by
        intro h
        apply hz
        change v ∈ W
        rw [h]
        exact hv)
      obtain ⟨xs,hlen,hxs⟩ := ih W₁
      refine ⟨(y,z)::xs,by simp [hlen],?_⟩
      have hfin := Submodule.finrank_lt_finrank_of_lt hstrict
      have hmin : min (finrank ℂ (I × J → ℂ)) (finrank ℂ W + (n+1)) ≤
          min (finrank ℂ (I × J → ℂ)) (finrank ℂ W₁ + n) :=
        min_le_min le_rfl (by omega)
      apply hmin.trans (hxs.trans (Submodule.finrank_mono ?_))
      apply sup_le
      · apply sup_le le_sup_left
        apply le_trans _ le_sup_right
        apply Submodule.span_mono
        rintro b (rfl : b = v)
        exact ⟨(y,z),by simp,rfl⟩
      · apply le_trans _ le_sup_right
        apply Submodule.span_mono
        rintro b ⟨a,ha,rfl⟩
        exact ⟨a,List.mem_cons_of_mem _ ha,rfl⟩

theorem actualSourceOnly_rank_from_active_packet
    {I T L P N F : Type*} [Fintype I] [Fintype T] [Fintype L]
    [Fintype P] [Fintype N] [Fintype F]
    (partition : P ⊕ F ≃ L) (nb : P → N → L) (rate w : P → N → ℂ)
    (Y₀ : I → L → ℂ) (Z₀ : L → T → ℂ)
    (hoff : ∀ d j, nb d j ∉ Set.range (fun p => partition (Sum.inl p)) → rate d j = 0) :
    let ev := fun p => partition (Sum.inl p)
    let B := (sourceOnlyPhysicalMatrix Y₀ Z₀ ev nb rate w).submatrix id (Sum.map ev id)
    ∃ (Y : I → L → ℂ) (Z : L → T → ℂ),
      (∀ i p, Y i (ev p) = Y₀ i (ev p)) ∧ (∀ p, Z (ev p) = Z₀ (ev p)) ∧
      min (finrank ℂ (I × T → ℂ)) (finrank ℂ (LinearMap.range B.mulVecLin) + Fintype.card F) ≤
        finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb rate w).mulVecLin) := by
  classical
  let ev := fun p : P => partition (Sum.inl p)
  let B := (sourceOnlyPhysicalMatrix Y₀ Z₀ ev nb rate w).submatrix id (Sum.map ev id)
  let W := LinearMap.range B.mulVecLin
  obtain ⟨xs,hlen,hxs⟩ := sourceOrdinary_rank_growth W (Fintype.card F)
  let e := (Fintype.equivFin F).trans (finCongr hlen.symm)
  let Y (i : I) (l : L) : ℂ :=
    (partition.symm l).elim (fun p => Y₀ i (ev p)) (fun f => (xs.get (e f)).1 i)
  let Z (l : L) : T → ℂ :=
    (partition.symm l).elim (fun p => Z₀ (ev p)) (fun f => (xs.get (e f)).2)
  have hy (i : I) (p : P) : Y i (ev p) = Y₀ i (ev p) := by simp [Y,ev]
  have hz (p : P) : Z (ev p) = Z₀ (ev p) := by simp [Z,ev]
  let M := sourceOnlyPhysicalMatrix Y Z ev nb rate w
  refine ⟨Y,Z,hy,hz,hxs.trans (Submodule.finrank_mono ?_)⟩
  apply sup_le
  · change LinearMap.range B.mulVecLin ≤ LinearMap.range M.mulVecLin
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    refine ⟨Sum.map ev id j,?_⟩
    funext p
    cases j with
    | inl j =>
      change Y p.1 (ev j) * Z (ev j) p.2 = Y₀ p.1 (ev j) * Z₀ (ev j) p.2
      rw [hy,hz]
    | inr d =>
      change (∑ j, Y p.1 (nb d j) * rate d j * w d j) * Z (ev d) p.2 =
        (∑ j, Y₀ p.1 (nb d j) * rate d j * w d j) * Z₀ (ev d) p.2
      rw [hz]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hp : nb d j ∈ Set.range ev
      · obtain ⟨l,hl⟩ := hp
        rw [← hl,hy]
      · rw [hoff d j hp,mul_zero,zero_mul,mul_zero,zero_mul]
  · change Submodule.span ℂ _ ≤ LinearMap.range M.mulVecLin
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
    let f := e.symm j
    apply Submodule.subset_span
    refine ⟨Sum.inl (partition (Sum.inr f)),?_⟩
    funext p
    change Y p.1 (partition (Sum.inr f)) * Z (partition (Sum.inr f)) p.2 = _
    simp only [Y,Z,Equiv.symm_apply_apply,Sum.elim_inr,f,Equiv.apply_symm_apply]
    rw [hj]
end
end RectangularH3.FirstAxes.SixOne
