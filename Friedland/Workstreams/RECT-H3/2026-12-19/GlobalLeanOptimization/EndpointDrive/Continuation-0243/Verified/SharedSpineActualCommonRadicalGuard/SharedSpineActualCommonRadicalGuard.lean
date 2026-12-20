import SharedSpineActualRadicalBorderPoly
import SharedSpineActualLocalSupportRankSymmetry
import SharedSpineActualOriginalNormalMvChart
import SharedSpineActualFreeNormalPoly
import SharedSpineActualMatrixCoordinatePivot

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

/-- The one extra polynomial factor to multiply into the already proved
Case 3a same-point selector. Its nonvanishing gives one common rank of
the *literal* bordered contact matrices, not distinct local ranges. -/
theorem actual_case3a_common_radical_guard
    {Z J q : Type} [Fintype J] [Fintype q] {a b c r μ : ℕ}
    (X : Fin r → Fin a → MvPolynomial Z ℂ) (Y : Fin r → Fin b → MvPolynomial Z ℂ)
    (Z₃ : Fin r → Fin c → MvPolynomial Z ℂ)
    (cover : ∀ x y z, ∃ v : Z → ℂ,
      (fun i j => eval v (X i j)) = x ∧ (fun i j => eval v (Y i j)) = y ∧
      (fun i j => eval v (Z₃ i j)) = z)
    (U : Submodule ℂ (Vel a b)) (bU : Basis J ℂ U) (s : Fin r)
    (P : Matrix (RawIndex a b c) q (MvPolynomial Z ℂ))
    (G₀ : MvPolynomial Z ℂ) (hG₀ : G₀ ≠ 0)
    (hMax : ∀ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ), (originalNormalMatrix x y z).rank ≤ μ)
    (hGood : ∀ v : Z → ℂ, eval v G₀ ≠ 0 →
      ((originalNormalMvMatrix X Y Z₃).map (eval v)).rank = μ ∧
      (∀ u, (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ (P.map (eval v) *ᵥ u) = 0) ∧
      ∀ N, (originalNormalMvMatrix X Y Z₃).map (eval v) *ᵥ N = 0 →
        ∃ u, P.map (eval v) *ᵥ u = N) :
    ∃ (κ : ℕ) (H : MvPolynomial (Z ⊕ q) ℂ), H ≠ 0 ∧ ∀ (v : Z → ℂ) (u : q → ℂ),
      eval v G₀ ≠ 0 → eval (Sum.elim v u) H ≠ 0 →
      ∀ i : Fin r, finrank ℂ (LinearMap.range (literalRadicalBorder
        (fun j => eval v (X i j)) (fun j => eval v (Y i j)) (fun j => eval v (Z₃ i j))
        (P.map (eval v) *ᵥ u) U)) = κ := by
  classical
  let x v := fun i j => eval v (X i j)
  let y v := fun i j => eval v (Y i j)
  let z v := fun i j => eval v (Z₃ i j)
  let M := originalNormalMvMatrix X Y Z₃
  let ρ := fun j => (bU j).val
  let C (i : Fin r) (v : Z → ℂ) (N : RawIndex a b c → ℂ) :=
    finrank ℂ (LinearMap.range (literalRadicalBorder (x v i) (y v i) (z v i) N U))
  let V (i : Fin r) (t : ℕ) := ∃ (v : Z → ℂ) (N : RawIndex a b c → ℂ),
    (M.map (eval v)).rank = μ ∧ M.map (eval v) *ᵥ N = 0 ∧ C i v N = t
  have hM (v : Z → ℂ) : M.map (eval v) = originalNormalMatrix (x v) (y v) (z v) :=
    originalNormalMvMatrix_eval X Y Z₃ v
  have hEx (Q : MvPolynomial Z ℂ) (hQ : Q ≠ 0) : ∃ v : Z → ℂ, eval v Q ≠ 0 := by
    have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    by_contra! hn
    exact hQ (MvPolynomial.funext fun v => (hn v).trans (map_zero _).symm)
  obtain ⟨v₀,hv₀⟩ := hEx G₀ hG₀
  let B := finrank ℂ (U × (Fin c → ℂ))
  have hBound (i : Fin r) (v : Z → ℂ) (N : RawIndex a b c → ℂ) : C i v N ≤ B :=
    LinearMap.finrank_range_le _
  let κ := Nat.findGreatest (V s) B
  have hHave : V s κ := Nat.findGreatest_spec (hBound s v₀ _) ⟨v₀,_,(hGood v₀ hv₀).1,
    (hGood v₀ hv₀).2.1 0,rfl⟩
  have permute (i j : Fin r) (t : ℕ) (h : V i t) : V j t := by
    obtain ⟨v,N,hr,hn,ht⟩ := h
    let π := Equiv.swap i j
    obtain ⟨v',hx,hy,hz⟩ := cover (x v ∘ π) (y v ∘ π) (z v ∘ π)
    change x v' = _ at hx
    change y v' = _ at hy
    change z v' = _ at hz
    have hEq : M.map (eval v') = (M.map (eval v)).submatrix
        (Equiv.prodCongr π (Equiv.refl _)) (Equiv.refl _) := by
      rw [hM,hM,hx,hy,hz,actual_support_mark_permutation]
    have hi : π j = i := Equiv.swap_apply_right _ _
    refine ⟨v',N,by rwa [hEq,Matrix.rank_submatrix],?_,?_⟩
    · rw [hEq,Matrix.submatrix_mulVec_equiv]
      exact congrArg (· ∘ Equiv.prodCongr π (Equiv.refl _)) hn
    · dsimp only [C] at ht ⊢
      rwa [hx,hy,hz,Function.comp_apply,Function.comp_apply,Function.comp_apply,hi]
  have hCap (i : Fin r) (v : Z → ℂ) (N : RawIndex a b c → ℂ)
      (hr : (M.map (eval v)).rank = μ) (hn : M.map (eval v) *ᵥ N = 0) : C i v N ≤ κ :=
    Nat.le_findGreatest (P := V s) (hBound i v N) (permute i s _ ⟨v,N,hr,hn,rfl⟩)
  have hAt (i : Fin r) : ∃ (v : Z → ℂ) (u : q → ℂ), eval v G₀ ≠ 0 ∧ C i v (P.map (eval v) *ᵥ u) = κ := by
    obtain ⟨v,N,hr,hn,hc⟩ := permute s i κ hHave
    obtain ⟨ni,qi,hqi,er,ec,hp⟩ := actual_matrix_rank_coordinate_pivot _ μ hr
    let : Fintype qi := hqi
    let : Fintype ni := Fintype.ofInjective (er ∘ Sum.inr) (er.injective.comp Sum.inr_injective)
    let D := (M.submatrix (fun k => er (.inl k)) (fun k => ec (.inl k))).det
    have hD (u : Z → ℂ) : eval u D = ((M.map (eval u)).submatrix
        (fun k => er (.inl k)) (fun k => ec (.inl k))).det := (eval u).map_det _
    have hvD : eval v D ≠ 0 := hD v ▸ hp
    have hD₀ : D ≠ 0 := fun e => hvD (by rw [e,map_zero])
    obtain ⟨F,hF⟩ := actual_original_normal_polynomial_chart X Y Z₃ er ec
      (fun x y z => by simpa only [Fintype.card_fin] using hMax x y z)
    obtain ⟨u,hu⟩ := (hF v hvD).2 N hn
    let NP := F *ᵥ (MvPolynomial.C ∘ u)
    let Q := actual_radical_border_poly NP (X i) (Y i) (Z₃ i) ρ
    have hNP (v' : Z → ℂ) : (fun j => eval v' (NP j)) = F.map (eval v') *ᵥ u := by
      funext j
      simp [NP,Matrix.mulVec,dotProduct]
    have hQR (v' : Z → ℂ) : (Q.map (eval v')).rank = C i v' (F.map (eval v') *ᵥ u) := by
      unfold Q C
      rw [actual_radical_border_poly_rank,hNP]
    have hvQ : (Q.map (eval v)).rank = κ := by rw [hQR,hu,hc]
    obtain ⟨_,_,_,eR,eC,hQ⟩ := actual_matrix_rank_coordinate_pivot _ κ hvQ
    let K := (Q.submatrix (fun k => eR (.inl k)) (fun k => eC (.inl k))).det
    have hK (v' : Z → ℂ) : eval v' K =
        ((Q.map (eval v')).submatrix
          (fun k => eR (.inl k)) (fun k => eC (.inl k))).det := (eval v').map_det _
    have hKn : K ≠ 0 := fun e => hQ (by rw [← hK,e,map_zero])
    obtain ⟨v',hnz⟩ := hEx (G₀*(D*K)) (mul_ne_zero hG₀ (mul_ne_zero hD₀ hKn))
    simp only [map_mul,mul_ne_zero_iff] at hnz
    have hlow := Matrix.rank_submatrix_le (Q.map (eval v'))
      (fun k => eR (.inl k)) (fun k => eC (.inl k))
    rw [Matrix.rank_of_det_ne_zero (hK v' ▸ hnz.2.2),Fintype.card_fin,hQR] at hlow
    have hzero := (hF v' hnz.2.1).1 u
    obtain ⟨u',hu'⟩ := (hGood v' hnz.1).2.2 _ hzero
    refine ⟨v',u',hnz.1,?_⟩
    rw [hu']
    exact le_antisymm (hCap i v' _ (hGood v' hnz.1).1 hzero) hlow
  let N' := actual_free_normal_polynomial P
  let Q (i : Fin r) := actual_radical_border_poly N'
    (fun j => MvPolynomial.rename Sum.inl (X i j))
    (fun j => MvPolynomial.rename Sum.inl (Y i j))
    (fun j => MvPolynomial.rename Sum.inl (Z₃ i j)) ρ
  have hQR (i : Fin r) (v : Z → ℂ) (u : q → ℂ) :
      ((Q i).map (eval (Sum.elim v u))).rank = C i v (P.map (eval v) *ᵥ u) := by
    unfold Q C
    rw [actual_radical_border_poly_rank]
    have hN' : (fun j => eval (Sum.elim v u) (N' j)) = P.map (eval v) *ᵥ u :=
      actual_free_normal_polynomial_eval P v u
    rw [hN']
    have hX : (fun j => eval (Sum.elim v u) (MvPolynomial.rename Sum.inl (X i j))) = x v i :=
      funext fun j => actual_free_normal_lift_raw_eval v u (X i j)
    have hY : (fun j => eval (Sum.elim v u) (MvPolynomial.rename Sum.inl (Y i j))) = y v i :=
      funext fun j => actual_free_normal_lift_raw_eval v u (Y i j)
    have hZ : (fun j => eval (Sum.elim v u) (MvPolynomial.rename Sum.inl (Z₃ i j))) = z v i :=
      funext fun j => actual_free_normal_lift_raw_eval v u (Z₃ i j)
    rw [hX,hY,hZ]
  have hHit (i : Fin r) : ∃ K : MvPolynomial (Z ⊕ q) ℂ, K ≠ 0 ∧
      ∀ v : Z → ℂ, ∀ u : q → ℂ, eval (Sum.elim v u) K ≠ 0 →
        κ ≤ C i v (P.map (eval v) *ᵥ u) := by
    obtain ⟨v,u,_,h⟩ := hAt i
    obtain ⟨_,_,_,er,ec,hd⟩ := actual_matrix_rank_coordinate_pivot _ κ ((hQR i v u).trans h)
    let K := ((Q i).submatrix (fun k => er (.inl k)) (fun k => ec (.inl k))).det
    have hK (v' : Z → ℂ) (u' : q → ℂ) : eval (Sum.elim v' u') K =
        (((Q i).map (eval (Sum.elim v' u'))).submatrix
          (fun k => er (.inl k)) (fun k => ec (.inl k))).det := (eval (Sum.elim v' u')).map_det _
    refine ⟨K,fun e => hd (by rw [← hK,e,map_zero]),?_⟩
    intro v' u' hh
    have hl := Matrix.rank_submatrix_le ((Q i).map (eval (Sum.elim v' u')))
      (fun k => er (.inl k)) (fun k => ec (.inl k))
    rwa [Matrix.rank_of_det_ne_zero (hK v' u' ▸ hh),Fintype.card_fin,hQR] at hl
  choose K hK using hHit
  refine ⟨κ,∏ i, K i,Finset.prod_ne_zero_iff.mpr (fun i _ => (hK i).1),?_⟩
  intro v u hv hu i
  rw [map_prod] at hu
  exact le_antisymm (hCap i v _ (hGood v hv).1 ((hGood v hv).2.1 u))
    ((hK i).2 v u (Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ _)))

#print axioms actual_case3a_common_radical_guard
end RectangularH3.SharedSpine.Literal
