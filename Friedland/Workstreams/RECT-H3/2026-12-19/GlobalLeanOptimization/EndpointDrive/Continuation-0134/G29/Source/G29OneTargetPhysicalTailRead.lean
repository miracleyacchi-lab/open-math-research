import G29OneTargetRawBanks
import G29OneTargetGroupSupport
import CyclicDonorTailRead0005
import CyclicLocalPivot0005
import CyclicExactRoster2342

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped BigOperators TensorProduct

noncomputable def donorCutCoef0005 (i : Fin 25) (u : CoefI i) (w : CoefI i → ℂ) (j : CoefI i) : ℂ := by
  classical
  exact if j≠u ∧ nativeGroup2342 i j=nativeGroup2342 i u then w j else 0

private theorem columnMap_range_bank (i : Fin 25) (Y : YBank i) :
    LinearMap.range (columnMap Y) = Submodule.span ℂ (Set.range Y) := by
  have h : columnMap Y = Fintype.linearCombination ℂ Y := by
    ext x
    simp [columnMap,Fintype.linearCombination_apply]
  rw [h,Fintype.range_linearCombination]

theorem columnMap_single_bank (i : Fin 25) (Y : YBank i) (u : CoefI i) :
    columnMap Y (Pi.single u 1) = Y u := by
  classical
  show ∑ j, (Pi.single u (1:ℂ) : CoefI i → ℂ) j • Y j = _
  simp

/-- Consume the exact selected reverse-step kernel frame in the actual
completion matrix, with no hypothesis of simultaneous raw genericity. -/
theorem g29_zero_tail_stage_mem0005
    (s : Fin 23) (i : Fin 25) (_hi : i = NewY 0 s)
    (Y : ∀ s, YBank (reverseOwner 0 s)) (t : RawYZ2320 → ℂ)
    (ht : ∀ i u, (fun l => t (rawYIndex2320 (nativeLabel i u) l)) =
      receiverZeroBanks Y i u)
    (P : (Fin 47 → ℂ) →ₗ[ℂ] VecK 0)
    (R : (Fin 75 → ℂ) →ₗ[ℂ] (CoordG 0 → ℂ))
    (hYn : Function.Injective (columnMap (Y s.castSucc)))
    (F : FrameF (NewY 0 s) (OldY 0 s)) (N : FrameN (NewY 0 s) (OldY 0 s))
    (Q : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-M (OldY 0 s).val) → ℂ))
    (hQ : Q.ker = Submodule.span ℂ (Set.range (Y s.castSucc)))
    (hFY : ∀ x, Q (columnMap (Y s.succ) x)=F.mulVec x)
    (hK : ∀ x, F.mulVec x=0 ↔ ∃ w, N.mulVec w=x)
    (hFs : ∀ e : Fin (47-M (OldY 0 s).val) ↪ CoefI (NewY 0 s),
      Function.Injective (F.submatrix id e).mulVec)
    (u : CoefI (NewY 0 s)) (hu : nativeGroup2342 (NewY 0 s) u=0)
    (v : CoordG 0) (hZ : R (fun l => t (rawZIndex2320 (nativeLabel (NewY 0 s) u) l)) = Pi.single v 1)
    (a : KernelD (NewY 0 s) (OldY 0 s)) :
    (P (columnMap (Y s.succ) (donorCutCoef0005 (NewY 0 s) u (N.col a)))) ⊗ₜ[ℂ]
        (Pi.single v 1 : CoordG 0 → ℂ) ∈
      LinearMap.range (cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342
        nativeSpeed2342 (fun _ k=>k) 0 t P R) := by
  classical
  subst i
  let i := NewY 0 s
  let j := OldY 0 s
  have hn : ownerNext2320 i = j := Fin.ext (reverse_next 0 s)
  have hYi (u : CoefI i) : (fun l => t (rawYIndex2320 (nativeLabel i u) l)) = Y s.succ u :=
    (ht i u).trans (congrFun (receiverZeroBanks_at_stage Y s.succ) u)
  have hYj (u : CoefI j) : (fun l => t (rawYIndex2320 (nativeLabel j u) l)) = Y s.castSucc u :=
    (ht j u).trans (congrFun (receiverZeroBanks_at_stage Y s.castSucc) u)
  have hzero (u : CoefI j) : Q (Y s.castSucc u)=0 := by
    apply LinearMap.mem_ker.mp
    exact hQ.symm ▸ Submodule.subset_span ⟨u,rfl⟩
  have hcols (u : CoefI i) : Q (Y s.succ u)=F.col u := by
    rw [←columnMap_single_bank i (Y s.succ) u,hFY, Matrix.mulVec_single_one]
  have hx : LinearIndependent ℂ (Y s.castSucc) := bank_independent_of_columnMap _ hYn
  have hD : (nativePivot2320 (fun p l => t (rawYIndex2320 p l)) i).det ≠ 0 := by
    apply native_det_of_local_pivot0005 _ i Q
    · change LinearIndependent ℂ (yBank2320 t (ownerNext2320 i))
      rw [hn,show yBank2320 t j = Y s.castSucc from funext hYj]
      exact hx
    · change ∀ u : CoefI (ownerNext2320 i), Q (yBank2320 t (ownerNext2320 i) u)=0
      rw [hn,show yBank2320 t j = Y s.castSucc from funext hYj]
      exact hzero
    · have hE : K (ownerNext2320 i).val = 47-M j.val := congrArg (fun g : Fin 25 => K g.val) hn
      let E : IIdx2320 i ≃ Fin (47-M j.val) := finCongr hE
      let L : Fin (47-M j.val) ↪ CoefI i := E.symm.toEmbedding.trans (firstOwn2320 i)
      have hh := (Matrix.mulVec_injective_iff.mp (hFs L)).comp E E.injective
      have he : (F.submatrix id L).col ∘ E =
          (fun u : IIdx2320 i => Q (fun l => t (rawYIndex2320
            (nativeLabel i (ownSplit2320 i (.inl u))) l))) := by
        funext u
        rw [hYi,hcols]
        change F.col (L (E u)) = F.col _
        have hL : L (E u) = ownSplit2320 i (.inl u) := by
          change ownSplit2320 i (.inl (E.symm (E u))) = _
          rw [E.symm_apply_apply]
        rw [hL]
      rwa [he] at hh
  have hv : Q (columnMap (Y s.succ) (N.col a))=0 := by
    rw [hFY]
    exact (hK _).mpr ⟨Pi.single a 1,Matrix.mulVec_single_one _ _⟩
  have hyker : columnMap (Y s.succ) (N.col a) ∈ LinearMap.range (columnMap (Y s.castSucc)) := by
    rw [columnMap_range_bank,hQ.symm]
    exact LinearMap.mem_ker.mpr hv
  obtain ⟨x,hx⟩ := hyker
  have hh : (∃ w : EIdx2320 i → ℂ, ∀ l : Fin 47,
      (∑ j, t (rawYIndex2320 (nativeLabel (ownerNext2320 i) j) l) * w j) +
      (∑ j, t (rawYIndex2320 (nativeLabel i j) l) * N.col a j) = 0) := by
    change ∃ w : CoefI (ownerNext2320 i) → ℂ, ∀ l : Fin 47,
      (∑ k, yBank2320 t (ownerNext2320 i) k l * w k) +
      (∑ k, yBank2320 t i k l * N.col a k) = 0
    rw [hn,show yBank2320 t j = Y s.castSucc from funext hYj,
      show yBank2320 t i = Y s.succ from funext hYi]
    refine ⟨-x,fun l=>?_⟩
    have hx' := congrFun hx l
    change ((∑ k, x k • Y s.castSucc k) : Fin 47 → ℂ) l =
      ((∑ k, N.col a k • Y s.succ k) : Fin 47 → ℂ) l at hx'
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hx'
    simp only [Pi.neg_apply,mul_neg]
    rw [Finset.sum_neg_distrib]
    rw [show (∑ k, Y s.castSucc k l * x k)=(∑ k, x k * Y s.castSucc k l) by simp only [mul_comm],
        show (∑ k, Y s.succ k l * N.col a k)=(∑ k, N.col a k * Y s.succ k l) by simp only [mul_comm],
        hx', neg_add_cancel]
  have hc := native_center_inj2342 i
  have hphysical := donor_cut_actual_mem0005 nativeGroup2342 nativeCenter2342 nativeSpeed2342
    (fun _ g => g) t i u (N.col a) hc hD hh
  change nativeGroup2342 i u=0 at hu
  rw [hu] at hphysical
  obtain ⟨w,hw⟩ := hphysical
  have hdcut : donorCutBank0005 nativeGroup2342 t i u (N.col a) =
      columnMap (Y s.succ) (donorCutCoef0005 i u (N.col a)) := by
    funext l
    simp only [donorCutBank0005,columnMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k≠u ∧ nativeGroup2342 i k=nativeGroup2342 i u
    · simp [h,donorCutCoef0005,congrFun (hYi k) l]
    · simp [h,donorCutCoef0005]
  refine ⟨w,?_⟩
  unfold cyclicProjectedCompletion0005
  simp only [LinearMap.comp_apply,hw,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul,hdcut]
  have hz' : R (fun l => t (rawZIndex2320 (nativeLabel i u) l)) = Pi.single v 1 := hZ
  rw [hz']

#print axioms g29_zero_tail_stage_mem0005
end RectangularH3.G29OneTarget
