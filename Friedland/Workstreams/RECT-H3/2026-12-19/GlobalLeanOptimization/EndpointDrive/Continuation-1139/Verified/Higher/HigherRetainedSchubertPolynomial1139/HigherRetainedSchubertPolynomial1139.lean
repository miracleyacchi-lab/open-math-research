import HigherRetainedNormalTarget1139
import SharedSpineSchubertRawPairPivot
import SharedSpineSchubertGraph

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine Matrix MvPolynomial

private theorem higher_kernel_frame_reindex1139
    {U V U' V' F : Type*} [Fintype V] [Fintype V'] [Fintype F]
    (B : Matrix U V ℂ) (A : Matrix V F ℂ)
    (er : U' ≃ U) (ec : V' ≃ V)
    (h : LinearMap.range A.mulVecLin = LinearMap.ker B.mulVecLin) :
    LinearMap.range (A.submatrix ec id).mulVecLin =
      LinearMap.ker (B.submatrix er ec).mulVecLin := by
  ext x
  have hA (v : F → ℂ) : (A.submatrix ec id).mulVec v = (A.mulVec v) ∘ ec :=
    Matrix.submatrix_mulVec_equiv A v ec (Equiv.refl F)
  have hB : (B.submatrix er ec).mulVec x = (B.mulVec (x ∘ ec.symm)) ∘ er :=
    Matrix.submatrix_mulVec_equiv B x er ec
  change (∃ v, (A.submatrix ec id).mulVec v = x) ↔ (B.submatrix er ec).mulVec x = 0
  constructor
  · rintro ⟨v,rfl⟩
    rw [hB,hA,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    have ha : A.mulVec v ∈ LinearMap.range A.mulVecLin := ⟨v,rfl⟩
    have hb : A.mulVec v ∈ LinearMap.ker B.mulVecLin := h ▸ ha
    have hk : B.mulVec (A.mulVec v) = 0 := LinearMap.mem_ker.mp hb
    rw [hk]
    rfl
  · intro hz
    rw [hB] at hz
    have hk : B.mulVec (x ∘ ec.symm) = 0 := by
      funext t
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using
        congrFun hz (er.symm t)
    have ha : x ∘ ec.symm ∈ LinearMap.range A.mulVecLin := h.symm ▸ LinearMap.mem_ker.mpr hk
    obtain ⟨v,hv⟩ := ha
    refine ⟨v,?_⟩
    rw [hA,show A.mulVec v = x ∘ ec.symm from hv,Function.comp_assoc,
      Equiv.symm_comp_self,Function.comp_id]

/-- A nonzero test on a target normal frame gives a nonzero polynomial
on the literal retained-cell coordinate variables. Wherever it is
nonzero, the same retained array has normal frames satisfying the
original test. There is no independent shared-cell re-sampling. -/
theorem higher_retained_schubert_polynomial1139
    {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {E f L : ℕ}
    (A : H → Matrix (Fin E) (Fin f) ℂ)
    (hA : ∀ i, Function.Injective (A i).mulVec)
    (hEF : L+f=E) (hRoom : 2*Fintype.card H+E < L+L)
    (hL : Fintype.card J + Fintype.card I + 2*(Fintype.card H-1) = L)
    (Q : MvPolynomial (H × Fin E × Fin f) ℂ)
    (hQ : eval (fun t => A t.1 t.2.1 t.2.2) Q ≠ 0) :
    ∃ P : MvPolynomial (HigherRetainedRecordCells H I J × Fin E) ℂ, P ≠ 0 ∧
      ∀ z : HigherRetainedRecordCells H I J × Fin E → ℂ, eval z P ≠ 0 →
        ∃ N : H → Matrix (Fin E) (Fin f) ℂ,
          eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
          ∀ i, LinearMap.range (N i).mulVecLin =
            LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin := by
  classical
  let K i := (J ⊕ I) ⊕ HigherIncidentCross H i
  let _ (i : H) : Fintype (HigherIncidentCross H i) := Fintype.ofFinite _
  let Xs := HigherRetainedRecordCells H I J × Fin E
  obtain ⟨R,hR⟩ := higher_retained_prescribed_normal_target1139 A hA hEF hRoom hL
  let z₀ : Xs → ℂ := fun t => R t.1 t.2
  let row (z : Xs → ℂ) (i : H) := higherRetainedRows (fun x j => z (x,j)) i
  have hrow (i : H) : Function.Injective (row z₀ i)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff.mpr (hR i).2
  choose pc hp using fun i => exists_pivot_rows (row z₀ i)ᵀ (hrow i)
  have hcard (i : H) : Fintype.card (Fin E) = Fintype.card (K i) + Fintype.card (Fin f) := by
    have hr : Module.finrank ℂ (LinearMap.range (row z₀ i).mulVecLin) +
        Module.finrank ℂ (LinearMap.ker (row z₀ i).mulVecLin) = E := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using
        (row z₀ i).mulVecLin.finrank_range_add_finrank_ker
    have hk : Module.finrank ℂ (LinearMap.ker (row z₀ i).mulVecLin) = f := by
      rw [← (hR i).1,LinearMap.finrank_range_of_inj (hA i),Module.finrank_pi,Fintype.card_fin]
    rw [hk] at hr
    have hc : (row z₀ i).rank = Fintype.card (K i) := by
      rw [← Matrix.rank_transpose,Matrix.rank,LinearMap.finrank_range_of_inj (hrow i),
        Module.finrank_pi]
    change (row z₀ i).rank + f = E at hr
    simp only [Fintype.card_fin]
    omega
  let ec (i : H) := pivot_reorder (pc i) (hcard i)
  let er (i : H) := Equiv.sumEmpty (K i) Empty
  let B (i : H) : Matrix (K i) (K i) (MvPolynomial Xs ℂ) :=
    fun r j => X (higherRetainedIncidentCell i r,ec i (.inl j))
  let C (i : H) : Matrix (K i) (Fin f) (MvPolynomial Xs ℂ) :=
    fun r j => X (higherRetainedIncidentCell i r,ec i (.inr j))
  let D (i : H) : Matrix Empty (K i) (MvPolynomial Xs ℂ) := 0
  let F (i : H) : Matrix Empty (Fin f) (MvPolynomial Xs ℂ) := 0
  have hM (z : Xs → ℂ) (i : H) :
      (Matrix.fromBlocks (B i) (C i) (D i) (F i)).map (eval z) =
        (row z i).submatrix (er i) (ec i) := by
    ext (r|r) (j|j)
    · exact MvPolynomial.eval_X _
    · exact MvPolynomial.eval_X _
    · exact r.elim
    · exact r.elim
  have hd (i : H) : ((B i).map (eval z₀)).det ≠ 0 := by
    have he : ((B i).map (eval z₀)) = ((row z₀ i)ᵀ.submatrix (pc i) id)ᵀ := by
      ext r j
      change eval z₀ (X (higherRetainedIncidentCell i r,ec i (.inl j))) =
        R (higherRetainedIncidentCell i r) (pc i j)
      rw [MvPolynomial.eval_X,pivot_reorder_inl]
    rw [he,Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hp i))
  let target (i : H) := (A i).submatrix (ec i) id
  have htarget (i : H) : Function.Injective (target i).mulVec := by
    intro v w hv
    have he (u : Fin f → ℂ) : (target i).mulVec u = ((A i).mulVec u) ∘ ec i :=
      Matrix.submatrix_mulVec_equiv (A i) u (ec i) (Equiv.refl (Fin f))
    rw [he,he] at hv
    apply hA i
    funext j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun hv ((ec i).symm j)
  have hKernel (i : H) : LinearMap.range (target i).mulVecLin =
      LinearMap.ker ((Matrix.fromBlocks (B i) (C i) (D i) (F i)).map (eval z₀)).mulVecLin := by
    rw [hM]
    exact higher_kernel_frame_reindex1139 (row z₀ i) (A i) (er i) (ec i) (hR i).1
  have hRank (i : H) (z : Xs → ℂ) :
      ((Matrix.fromBlocks (B i) (C i) (D i) (F i)).map (eval z)).rank ≤ Fintype.card (K i) := by
    simpa only [Fintype.card_sum,Fintype.card_empty,Nat.add_zero] using
      Matrix.rank_le_card_height ((Matrix.fromBlocks (B i) (C i) (D i) (F i)).map (eval z))
  choose N hAt hRead using fun i =>
    actual_normal_fixed_pivot_polynomial_frame (B i) (C i) (D i) (F i) (fun _ => True)
      (fun z _ => hRank i z) z₀ trivial (hd i) (target i) (htarget i) (hKernel i)
  let V (i : H) := (N i).submatrix (ec i).symm id
  have hMap (z : Xs → ℂ) (i : H) :
      (V i).map (eval z) = ((N i).map (eval z)).submatrix (ec i).symm id := rfl
  let Test := aeval (fun t : H × Fin E × Fin f => V t.1 t.2.1 t.2.2) Q
  have hTest (z : Xs → ℂ) : eval z Test =
      eval (fun t : H × Fin E × Fin f => ((V t.1).map (eval z)) t.2.1 t.2.2) Q := by
    change aeval z (aeval (fun t : H × Fin E × Fin f => V t.1 t.2.1 t.2.2) Q) = _
    rw [comp_aeval_apply]
    rfl
  have hAtV (i : H) : (V i).map (eval z₀) = A i := by
    rw [hMap,hAt]
    ext j l
    simp [target]
  have hn : eval z₀ Test ≠ 0 := by simpa only [hTest,hAtV] using hQ
  have hD (z : Xs → ℂ) (i : H) : eval z (B i).det = ((B i).map (eval z)).det :=
    (eval z).map_det _
  let P := Test * ∏ i, (B i).det
  have hP (z : Xs → ℂ) : eval z P ≠ 0 ↔
      eval z Test ≠ 0 ∧ ∀ i, ((B i).map (eval z)).det ≠ 0 := by
    simp only [P,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,
      true_implies,hD]
  refine ⟨P,fun he => (hP z₀).2 ⟨hn,hd⟩ (by rw [he,map_zero]), ?_⟩
  intro z hz
  obtain ⟨hQz,hDz⟩ := (hP z).1 hz
  refine ⟨fun i => (V i).map (eval z), hTest z ▸ hQz, fun i => ?_⟩
  have hk := hRead i z trivial (hDz i)
  rw [hM] at hk
  have he := higher_kernel_frame_reindex1139 ((row z i).submatrix (er i) (ec i))
    ((N i).map (eval z)) (er i).symm (ec i).symm hk
  simpa only [hMap,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Function.comp_id,
    Matrix.submatrix_id_id] using he

#print axioms higher_retained_schubert_polynomial1139
end RectangularH3.LowDeficit
