import FourQuotientGeneric1405
import FourReceiverSpan1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- Reindex the original source coordinate rows only once. The quotient
and every ordinary/marked source test remain exactly the same matrix. -/
theorem paper_raw_test_reindex1405 {R S:Type*} [Fintype R] [Fintype S]
    {D m k l:ℕ} (e:S≃R)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix R (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×R) ℂ) :
    paperRawQuotientTests1405 t ζ (Y.submatrix e id) w u
      (fun r p=>P r (p.1,e p.2))=paperRawQuotientTests1405 t ζ Y w u P := by
  ext ⟨h|j,i⟩ ⟨r,x⟩
  · change (∑ s:S,P r (h,e s)*Y (e s) i)*ζ i x=(∑ s:R,P r (h,s)*Y s i)*ζ i x
    exact congrArg (fun z:ℂ=>z*ζ i x) (e.sum_comp (fun s:R=>P r (h,s)*Y s i))
  · change (∑ s:S,P r (0,e s)*markedMoment1405 t (Y.submatrix e id) w u j i s)*ζ i x=
      (∑ s:R,P r (0,s)*markedMoment1405 t Y w u j i s)*ζ i x
    have he (s:S):markedMoment1405 t (Y.submatrix e id) w u j i s=markedMoment1405 t Y w u j i (e s):=rfl
    simp_rw [he]
    exact congrArg (fun z:ℂ=>z*ζ i x) (e.sum_comp (fun s:R=>P r (0,s)*markedMoment1405 t Y w u j i s))

/-- On one original quotient variable space, intersect the actual full
quotient rank condition with the real pure-pair kernel frame. The source
Y and its D kernel weights stay fixed; there is one common P and one
actual receiving pair list. -/
theorem paper_actual_pair_frame1405 {e D m k l b:ℕ} {W:Fin D→ℕ}
    (hb:e+(∑j,W j)=b) (hk:k<b)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ)
    (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ) (w:Fin D→Fin m→ℂ) (u:ℕ)
    (hY:Function.Surjective Y.mulVec) (hw:∀j,Y.mulVec (w j)=0)
    (hRank:∃ P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ,
      Function.Injective (paperRawQuotientTests1405 t ζ Y w u P).mulVec) :
    ∃ (Y₀:Matrix (Fin b) (Fin m) ℂ)
      (P:Matrix (Fin k) (Fin 2×Fin b) ℂ)
      (s:Fin (2*b-k)→ℂ) (y:Fin (2*b-k)→Fin b→ℂ),
      Function.Surjective Y₀.mulVec ∧ (∀j,Y₀.mulVec (w j)=0) ∧
      Function.Injective s ∧ Function.Surjective (Matrix.of (fun v j=>y j v)).mulVec ∧ Function.Surjective P.mulVec ∧
      Function.Injective (pairMatrix1302 s y).mulVec ∧
      LinearMap.range (pairMatrix1302 s y).mulVecLin=LinearMap.ker P.mulVecLin ∧
      Function.Injective (paperRawQuotientTests1405 t ζ Y₀ w u P).mulVec := by
  classical
  have hcard:Fintype.card (Fin b)=Fintype.card (PaperRows1405 e D W) := by
    simpa only [PaperRows1405,Fintype.card_fin,Fintype.card_sum,Fintype.card_sigma] using hb.symm
  let E:Fin b≃PaperRows1405 e D W:=Fintype.equivOfCardEq hcard
  let Y₀:=Y.submatrix E id
  have hY₀:Function.Surjective Y₀.mulVec := by
    intro z
    obtain ⟨w',hw'⟩:=hY (z∘E.symm)
    refine ⟨w',?_⟩
    funext i
    have hh:=congrFun hw' (E i)
    simpa [Y₀,Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using hh
  have hw₀:∀j,Y₀.mulVec (w j)=0 := by
    intro j
    funext i
    have hh:=congrFun (hw j) (E i)
    exact hh
  obtain ⟨P,hP⟩:=hRank
  have hR:∃P':Matrix (Fin k) (Fin 2×Fin b) ℂ,Function.Injective (paperRawQuotientTests1405 t ζ Y₀ w u P').mulVec := by
    refine ⟨fun r p=>P r (p.1,E p.2),?_⟩
    unfold Y₀
    rw [paper_raw_test_reindex1405 E t ζ Y w u P]
    exact hP
  have hG:=paper_quotient_rank_generic1405 t ζ Y₀ w u hR
  have hQ:=generic_pencil_real_pair_frame1302 hk
  have hBlock:=pencil_second_block_generic1405 hk.le
  obtain ⟨p,hTest,hFrame,hP₂⟩:=(hG.and (hQ.and hBlock)).nonempty
  obtain ⟨s,y,hs,hP',hM,hKer⟩:=hFrame
  exact ⟨Y₀,rawP1302 p,s,y,hY₀,hw₀,hs,pair_frame_receiver_span1405 _ s y hP₂ hKer,hP',hM,hKer,hTest⟩

#print axioms paper_raw_test_reindex1405
#print axioms paper_actual_pair_frame1405
end
end RectangularH3.Four.V24
