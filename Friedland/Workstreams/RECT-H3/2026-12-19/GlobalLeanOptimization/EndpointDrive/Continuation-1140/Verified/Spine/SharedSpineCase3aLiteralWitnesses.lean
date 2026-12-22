import SharedSpineCase3aOriginalMaxConormal
import SharedSpineActualLocalSupportRankSymmetry
import SharedSpineActualLocalSupportChartTransfer
import SharedSpineActualOutsideRows
import SharedSpineActualOutsideMinorPolynomial
import SharedSpineActualStaticSupportRankReadback
import Mathlib.LinearAlgebra.Vandermonde

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

private theorem some_eval_ne {Z : Type} {P : MvPolynomial Z ℂ} (hP : P ≠ 0) :
    ∃ v, eval v P ≠ 0 := by
  let : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  by_contra! he
  exact hP (MvPolynomial.funext fun u => (he u).trans (map_zero _).symm)

set_option maxHeartbeats 2400000 in
/-- Concrete local and kept-column witnesses. The supplied chart is the
original global normal maximum chart. For every relabelled witness its own
actual pivot is used before sending the nonvanishing back to this chart. -/
theorem actual_case3a_literal_witnesses
    {a b c r μ p : ℕ} (hcr : c < r) (pa : Fin a) (pb : Fin b)
    {q I : Type} [Fintype q] [Fintype I] (bU : Basis I ℂ (rawPairZeroChart pa pb)) :
    let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
    let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
    let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
    let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
    let x (v : Z → ℂ) i j := eval v (X i j)
    let y (v : Z → ℂ) i j := eval v (Y i j)
    let z (v : Z → ℂ) i j := eval v (Z₃ i j)
    let A := originalNormalMvMatrix X Y Z₃
    ∀ (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
      (B₀ : MvPolynomial Z ℂ) (_ : B₀ ≠ 0)
      (Nmax : MvPolynomial (Z ⊕ q) ℂ) (_ : Nmax ≠ 0)
      (_ : ∀ x' y' z', (originalNormalMatrix x' y' z' :
        Matrix (RawArm a b c r) (RawIndex a b c) ℂ).rank ≤ μ)
      (_ : ∀ x' y' z' N, (originalNormalMatrix x' y' z' :
        Matrix (RawArm a b c r) (RawIndex a b c) ℂ).rank = μ →
        originalNormalMatrix x' y' z' *ᵥ N = 0 → finrank ℂ (LinearMap.range (rawNormal N)) ≤ p)
      (_ : ∀ v, eval v B₀ ≠ 0 → (A.map (eval v)).rank = μ ∧
        (∀ u, A.map (eval v) *ᵥ (P.map (eval v) *ᵥ u) = 0) ∧
        ∀ N, A.map (eval v) *ᵥ N = 0 → ∃ u, P.map (eval v) *ᵥ u = N)
      (_ : ∀ v u, eval v B₀ ≠ 0 → eval (Sum.elim v u) Nmax ≠ 0 →
        finrank ℂ (LinearMap.range (rawNormal (P.map (eval v) *ᵥ u))) = p),
    ∃ (w : ℕ) (keep : Fin w ↪ Fin r)
      (rows : {i : Fin r // i ∉ Set.range keep} → Fin w → rawPairZeroChart pa pb),
      (∀ x' y' z' N, (∀ i, x' i pa ≠ 0) → (∀ i, y' i pb ≠ 0) →
        (originalNormalMatrix x' y' z' :
          Matrix (RawArm a b c r) (RawIndex a b c) ℂ).rank = μ →
        originalNormalMatrix x' y' z' *ᵥ N = 0 →
        finrank ℂ (LinearMap.range (rawNormal N)) = p →
        ∀ i, (actual_static_support_restriction N (x' i) (y' i) (fun t => (bU t).val)).rank ≤ w) ∧
      (∀ i, ∃ v u, eval v B₀ ≠ 0 ∧ eval (Sum.elim v u) Nmax ≠ 0 ∧
        (actual_static_support_restriction (P.map (eval v) *ᵥ u) (x v i) (y v i)
          (fun t => (bU t).val)).rank = w) ∧
      ∀ i : {i : Fin r // i ∉ Set.range keep}, ∃ v u,
        eval v B₀ ≠ 0 ∧ eval (Sum.elim v u) Nmax ≠ 0 ∧
        Matrix.det (Matrix.of (fun t l : Fin w =>
          rawNormal (P.map (eval v) *ᵥ u) (z v (keep l))
            (pairD (x v i.val) (rows i t).val.1 (y v i.val) (rows i t).val.2))) ≠ 0 := by
  classical
  dsimp only
  intro P B₀ hB₀ Nmax hNmax hMax hNormBound hGood hNorm
  let U := rawPairZeroChart pa pb
  let Z := ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (.inl (.inr (i,j)))
  let Z₃ (i : Fin r) (j : Fin c) : MvPolynomial Z ℂ := MvPolynomial.X (.inr (i,j))
  let x (v : Z → ℂ) i j := eval v (X i j)
  let y (v : Z → ℂ) i j := eval v (Y i j)
  let z (v : Z → ℂ) i j := eval v (Z₃ i j)
  let A := originalNormalMvMatrix X Y Z₃
  let N (v : Z → ℂ) (u : q → ℂ) := P.map (eval v) *ᵥ u
  let ρ (t : I) := (bU t).val
  let XY := ∏ i, X i pa * Y i pb
  have hXY : XY ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  have hXY' (v : Z → ℂ) (hv : eval v XY ≠ 0) (i : Fin r) :
      x v i pa ≠ 0 ∧ y v i pb ≠ 0 := by
    have hx : (∏ i : Fin r, x v i pa * y v i pb) ≠ 0 := by
      simpa only [XY, map_prod, map_mul] using hv
    exact mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  let e : Fin (r-1+1) ≃ Fin r := finCongr (by omega)
  have hc : c ≤ r-1 := by omega
  let chooseZ (i : Fin r) (j : Fin c) : Fin r :=
    e ((e.symm i).succAbove (Fin.castLE hc j))
  have hzNe (i : Fin r) (j : Fin c) : chooseZ i j ≠ i := by
    intro he
    apply Fin.succAbove_ne (e.symm i) (Fin.castLE hc j)
    exact e.injective (he.trans (e.apply_symm_apply i).symm)
  have hzInj (i : Fin r) : Function.Injective (chooseZ i) :=
    e.injective.comp (Fin.succAbove_right_injective.comp (Fin.castLE_injective _))
  let DZ (i : Fin r) : MvPolynomial Z ℂ := (Matrix.of (fun j : Fin c => Z₃ (chooseZ i j))).det
  have hzDet (v : Z → ℂ) (i : Fin r) :
      eval v (DZ i) = (Matrix.of (fun j : Fin c => z v (chooseZ i j))).det := (eval v).map_det _
  have hDZ (i : Fin r) : DZ i ≠ 0 := by
    let v : Z → ℂ := Sum.elim (fun _ => 0) (fun jk => (jk.1.val : ℂ)^jk.2.val)
    have hv : eval v (DZ i) = (Matrix.vandermonde (fun j => ((chooseZ i j).val : ℂ))).det := by
      rw [hzDet]
      congr 1
      ext j k
      simp [z,Z₃,v,Matrix.vandermonde_apply]
    have hinj : Function.Injective (fun j => ((chooseZ i j).val : ℂ)) :=
      Nat.cast_injective.comp (Fin.val_injective.comp (hzInj i))
    exact fun hh => (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) (by rw [← hv,hh,map_zero])
  let C := B₀ * (XY * ∏ i, DZ i)
  have hC : C ≠ 0 := mul_ne_zero hB₀ (mul_ne_zero hXY (Finset.prod_ne_zero_iff.mpr fun i _ => hDZ i))
  have hCread (v : Z → ℂ) (hv : eval v C ≠ 0) :
      eval v B₀ ≠ 0 ∧ eval v XY ≠ 0 ∧ ∀ i, eval v (DZ i) ≠ 0 := by
    have hh : eval v B₀ * (eval v XY * ∏ i, eval v (DZ i)) ≠ 0 := by
      simpa only [C,map_mul,map_prod] using hv
    exact ⟨left_ne_zero_of_mul hh,left_ne_zero_of_mul (right_ne_zero_of_mul hh),
      fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hh)) i (Finset.mem_univ _)⟩
  have hA v : A.map (eval v) = originalNormalMatrix (x v) (y v) (z v) :=
    originalNormalMvMatrix_eval X Y Z₃ v
  let lift (G : MvPolynomial Z ℂ) := rename (Sum.inl : Z → Z ⊕ q) G
  have hlift (G : MvPolynomial Z ℂ) (hG : G ≠ 0) : lift G ≠ 0 := by
    intro hn
    exact hG (rename_injective _ Sum.inl_injective (by simpa only [map_zero] using hn))
  have hsplit (t : Z ⊕ q → ℂ) : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by
    funext v
    cases v <;> rfl
  have hstart : ∃ v u, eval v C ≠ 0 ∧ eval (Sum.elim v u) Nmax ≠ 0 := by
    obtain ⟨t,ht⟩ := some_eval_ne (mul_ne_zero (hlift C hC) hNmax)
    let v : Z → ℂ := t ∘ Sum.inl
    let u : q → ℂ := t ∘ Sum.inr
    rw [← hsplit t] at ht
    change eval (Sum.elim v u) (lift C * Nmax) ≠ 0 at ht
    have hh : eval v C * eval (Sum.elim v u) Nmax ≠ 0 := by
      simpa only [map_mul,lift,actual_free_normal_lift_raw_eval] using ht
    exact ⟨v,u,mul_ne_zero_iff.mp hh⟩
  obtain ⟨v₀,u₀,hC₀,hN₀⟩ := hstart
  have hg₀ := (hCread v₀ hC₀).1
  let s₀ : Fin r := ⟨0,by omega⟩
  obtain ⟨w,x₀,y₀,z₀,N₀,hx₀,hy₀,hr₀,hn₀,hp₀,hw₀,hUpper⟩ :=
    actual_local_support_rank_max_exists pa pb bU s₀ (x v₀) (y v₀) (z v₀) (N v₀ u₀)
      (fun i => (hXY' v₀ (hCread v₀ hC₀).2.1 i).1)
      (fun i => (hXY' v₀ (hCread v₀ hC₀).2.1 i).2)
      (hA v₀ ▸ (hGood v₀ hg₀).1) (hA v₀ ▸ (hGood v₀ hg₀).2.1 u₀)
      (hNorm v₀ u₀ hg₀ hN₀)
  -- Reconstruct an actual pivot chart for each source, not a free normal unrelated to it.
  have hSrc (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N' : RawIndex a b c → ℂ) (hr' : (originalNormalMatrix x' y' z').rank = μ)
      (hn' : originalNormalMatrix x' y' z' *ᵥ N' = 0) :
      ∃ (q' : Type) (_ : Fintype q') (P' : Matrix (RawIndex a b c) q' (MvPolynomial Z ℂ))
        (B' : MvPolynomial Z ℂ) (v : Z → ℂ) (u : q' → ℂ),
        eval v B' ≠ 0 ∧ x v=x' ∧ y v=y' ∧ z v=z' ∧ P'.map (eval v) *ᵥ u=N' ∧
        ∀ w, eval w B' ≠ 0 → ∀ t, (A.map (eval w)) *ᵥ (P'.map (eval w) *ᵥ t)=0 := by
    obtain ⟨n,q',hq',er,ec,hdet⟩ := actual_matrix_rank_coordinate_pivot _ μ hr'
    let : Fintype q' := hq'
    let : Fintype n := Fintype.ofInjective (er ∘ Sum.inr) (er.injective.comp Sum.inr_injective)
    obtain ⟨Q,hQ⟩ := actual_original_normal_polynomial_chart X Y Z₃ er ec
      (by simpa only [Fintype.card_fin] using hMax)
    let B' := (A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))).det
    let v : Z → ℂ := Sum.elim (Sum.elim (fun t => x' t.1 t.2) (fun t => y' t.1 t.2))
      (fun t => z' t.1 t.2)
    have ex : x v = x' := by funext i j; exact MvPolynomial.eval_X _
    have ey : y v = y' := by funext i j; exact MvPolynomial.eval_X _
    have ez : z v = z' := by funext i j; exact MvPolynomial.eval_X _
    have ha : A.map (eval v) = originalNormalMatrix x' y' z' := by rw [hA,ex,ey,ez]
    have hB' : eval v B' ≠ 0 := by
      have hh : eval v B' = ((A.map (eval v)).submatrix
        (fun i => er (.inl i)) (fun j => ec (.inl j))).det := (eval v).map_det _
      rwa [hh,ha]
    obtain ⟨u,hu⟩ := (hQ v hB').2 N' (by rwa [ha])
    exact ⟨q',hq',Q,B',v,u,hB',ex,ey,ez,hu,fun v hv => (hQ v hv).1⟩
  have localW (i : Fin r) : ∃ v u, eval v C ≠ 0 ∧
      finrank ℂ (LinearMap.range (rawNormal (N v u))) = p ∧
      (actual_static_support_restriction (N v u) (x v i) (y v i) ρ).rank = w := by
    let π := Equiv.swap i s₀
    have hπ : π i = s₀ := Equiv.swap_apply_left _ _
    have ⟨hπr,hπn⟩ := actual_normal_relabel_rank_kernel x₀ y₀ z₀ N₀ π
    obtain ⟨q',hq',P',B',v',u',hB',hx,hy,_,hn,hGood'⟩ :=
      hSrc (x₀ ∘ π) (y₀ ∘ π) (z₀ ∘ π) N₀ (hπr.trans hr₀) (hπn.mpr hn₀)
    let : Fintype q' := hq'
    let F := P' *ᵥ (MvPolynomial.C ∘ u')
    have hF (a : Z → ℂ) : (fun k => eval a (F k)) = P'.map (eval a) *ᵥ u' := by
      funext k
      simp [F,Matrix.mulVec,dotProduct]
    obtain ⟨G,hG,hGrow⟩ := actual_raw_conormal_rank_mv_guard F v'
    have hLocal : (actual_static_support_restriction (P'.map (eval v') *ᵥ u') (x v' i) (y v' i) ρ).rank = w := by
      rw [hn,hx,hy]
      simpa only [Function.comp_apply,hπ] using hw₀
    obtain ⟨v,u,hv,hGV,hu,hW⟩ := actual_local_support_witness_transfer_between_normal_charts
      i X Y Z₃ ρ P' P B' C G hC hGood'
      (fun a h => (hGood a (hCread a h).1).2.2) v' u' hB' hG hLocal
    have hB := (hCread v hv).1
    have hn' : originalNormalMatrix (x v) (y v) (z v) *ᵥ N v u = 0 :=
      hA v ▸ (hGood v hB).2.1 u
    have hr' := hA v ▸ (hGood v hB).1
    have hp' := hGrow v hGV
    rw [hF,hF,hn,← hu,hp₀] at hp'
    have hpeq := le_antisymm (hNormBound _ _ _ _ hr' hn') hp'
    exact ⟨v,u,hv,hpeq,le_antisymm (hUpper _ _ _ _ (fun j => (hXY' v (hCread v hv).2.1 j).1)
      (fun j => (hXY' v (hCread v hv).2.1 j).2) hr' hn' hpeq i) hW⟩
  -- The width fits in the third axis, hence leaves an exterior label.
  have hwc : w ≤ c := by
    rw [← hw₀]
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width
      (actual_static_support_restriction N₀ (x₀ s₀) (y₀ s₀) ρ)
  let keep : Fin w ↪ Fin r := ⟨Fin.castLE (hwc.trans hcr.le), Fin.castLE_injective _⟩
  have forth (i : {i : Fin r // i ∉ Set.range keep}) :
      ∃ rows : Fin w → U, ∃ v u, Matrix.det (Matrix.of (fun t l : Fin w =>
        rawNormal (N v u) (z v (keep l))
          (pairD (x v i.val) (rows t).val.1 (y v i.val) (rows t).val.2))) ≠ 0 := by
    obtain ⟨v,u,hv,_,hw⟩ := localW i.val
    let M := Matrix.of (fun j : Fin c => z v (chooseZ i.val j))
    have hdet : M.det ≠ 0 := (hzDet v i.val) ▸ (hCread v hv).2.2 i.val
    have hZ : Submodule.span ℂ (Set.range (fun j : {j : Fin r // j ≠ i.val} => z v j.val)) = ⊤ := by
      have hspan : Submodule.span ℂ (Set.range M.row) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [← Matrix.rank_eq_finrank_span_row M,Matrix.rank_of_det_ne_zero hdet,Module.finrank_pi]
      apply top_unique
      rw [← hspan]
      apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨⟨chooseZ i.val j,hzNe _ _⟩,rfl⟩
    have hB := (hCread v hv).1
    obtain ⟨π,R,_,hn,hr,hdet'⟩ := actual_outside_fixed_rows_of_third_span i.val keep
      (fun j h => i.property ⟨j,h⟩) (z v) hZ (x v) (y v) (N v u) U
      (hA v ▸ (hGood v hB).2.1 u) (by rwa [← actual_static_support_restriction_rank_eq _ _ _ U bU])
    obtain ⟨q',hq',P',B',v',u',hB',hx,hy,hz,hn',hs⟩ :=
      hSrc (x v ∘ π) (y v ∘ π) (z v ∘ π) (N v u) (hr.trans (hA v ▸ (hGood v hB).1)) hn
    let : Fintype q' := hq'
    obtain ⟨v2,u2,_,hh⟩ := actual_outside_minor_transfer X Y Z₃ i.val keep
      (fun t => (R t).val) P' P B' C hC hs
      (fun a h => (hGood a (hCread a h).1).2.2) v' u' hB' (by
        change Matrix.det (Matrix.of (fun t l : Fin w => rawNormal
          (P'.map (eval v') *ᵥ u') (z v' (keep l))
          (pairD (x v' i.val) (R t).val.1 (y v' i.val) (R t).val.2))) ≠ 0
        rw [hn',hx,hy,hz]
        exact hdet')
    exact ⟨R,v2,u2,hh⟩
  choose rows hRows using forth
  -- Product selection retains the *same* maximal normal layer for each witness.
  let N' := actual_free_normal_polynomial P
  let X' i j := lift (X i j)
  let Y' i j := lift (Y i j)
  let Z' i j := lift (Z₃ i j)
  let G := lift C * Nmax
  have hG : G ≠ 0 := mul_ne_zero (hlift C hC) hNmax
  have chooseGuard (J : MvPolynomial (Z ⊕ q) ℂ) (hJ : J ≠ 0) :
      ∃ v u, eval v C ≠ 0 ∧ eval (Sum.elim v u) Nmax ≠ 0 ∧ eval (Sum.elim v u) J ≠ 0 := by
    obtain ⟨t,ht⟩ := some_eval_ne (mul_ne_zero hG hJ)
    let v : Z → ℂ := t ∘ Sum.inl
    let u : q → ℂ := t ∘ Sum.inr
    rw [← hsplit t] at ht
    change eval (Sum.elim v u) (G * J) ≠ 0 at ht
    have hh : eval v C * eval (Sum.elim v u) Nmax * eval (Sum.elim v u) J ≠ 0 := by
      simpa only [G,map_mul,lift,actual_free_normal_lift_raw_eval] using ht
    exact ⟨v,u,left_ne_zero_of_mul (left_ne_zero_of_mul hh),
      right_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩
  refine ⟨w,keep,rows,hUpper,?_,?_⟩
  · intro i
    obtain ⟨v,u,_,_,hw⟩ := localW i
    have hw' : (actual_static_support_restriction (fun j => eval (Sum.elim v u) (N' j))
        (fun j => eval (Sum.elim v u) (X' i j)) (fun j => eval (Sum.elim v u) (Y' i j)) ρ).rank = w := by
      simp only [N',actual_free_normal_polynomial_eval,X',Y',lift,actual_free_normal_lift_raw_eval]
      exact hw
    obtain ⟨n,q',hq',er,ec,J,hJ,_,hEval⟩ := actual_support_minor_polynomial_guard
      N' (X' i) (Y' i) ρ (Sum.elim v u) hw'
    obtain ⟨v2,u2,hC2,hN2,hJ2⟩ := chooseGuard J hJ
    have hB2 := (hCread v2 hC2).1
    have he := hEval (Sum.elim v2 u2)
    simp only [N',actual_free_normal_polynomial_eval,X',Y',lift,actual_free_normal_lift_raw_eval] at he
    have hlow := Matrix.rank_submatrix_le (actual_static_support_restriction
      (N v2 u2) (x v2 i) (y v2 i) ρ) (fun t => er (.inl t)) (fun t => ec (.inl t))
    have hdet : _ := he ▸ hJ2
    rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_fin] at hlow
    refine ⟨v2,u2,hB2,hN2,le_antisymm (hUpper _ _ _ _ (fun j => (hXY' v2 (hCread v2 hC2).2.1 j).1)
      (fun j => (hXY' v2 (hCread v2 hC2).2.1 j).2) (hA v2 ▸ (hGood v2 hB2).1)
      (hA v2 ▸ (hGood v2 hB2).2.1 u2) (hNorm v2 u2 hB2 hN2) i) hlow⟩
  · intro i
    let J := actual_outside_minor_polynomial N' (X' i.val) (Y' i.val) (Z' ∘ keep)
      (fun t => (rows i t).val)
    have hEval (v : Z → ℂ) (u : q → ℂ) : eval (Sum.elim v u) J =
        Matrix.det (Matrix.of (fun t l : Fin w => rawNormal (N v u) (z v (keep l))
          (pairD (x v i.val) (rows i t).val.1 (y v i.val) (rows i t).val.2))) := by
      simpa only [N',X',Y',Z',lift,actual_free_normal_polynomial_eval,actual_free_normal_lift_raw_eval,
        Function.comp_apply] using
        actual_outside_minor_polynomial_eval N' (X' i.val) (Y' i.val) (Z' ∘ keep)
          (fun t => (rows i t).val) (Sum.elim v u)
    obtain ⟨v,u,hvu⟩ := hRows i
    have hJ : J ≠ 0 := fun hh => hvu (by rw [← hEval,hh,map_zero])
    obtain ⟨v2,u2,hC2,hN2,hJ2⟩ := chooseGuard J hJ
    exact ⟨v2,u2,(hCread v2 hC2).1,hN2,hEval v2 u2 ▸ hJ2⟩

#print axioms actual_case3a_literal_witnesses
end RectangularH3.SharedSpine.Literal
