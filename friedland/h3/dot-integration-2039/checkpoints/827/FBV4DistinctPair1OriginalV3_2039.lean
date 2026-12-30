import FBV4DistinctPair1SemanticAmbientV5_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal
import FBSameMarkedFlattenV2_2039

/- SOURCE ONLY. Final semantic-to-original transport for exact DISTINCT
pair1 (a25, width4/4, 71 ordinary labels each, fixed receiver owner1).
No rank scan: the semantic proof used explicit literal polynomials and
actual physical direction groups. Only actual finite coordinate/label
bijections and exact original template row/column read remain here. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def dp1OrigSrcEquiv2039 : LOsrc 1≃DP1Label2039 :=
  Fintype.equivOfCardEq ((Fintype.card_fin 71).trans dp1LabelCard2039.symm)
def dp1OrigRecvEquiv2039 : LOdst 1≃DP1ReceiverLabel2039 :=
  Fintype.equivOfCardEq ((Fintype.card_fin 71).trans dp1ReceiverCard2039.symm)

def dp1OrigFreeEquiv2039 : LU 1≃DP1Nonleader2039 :=
  (smFlat3 19).symm.trans dp1RankEquiv2039.symm
def dp1OrigD2039 : LD 1≃DP1D2039 := (smFlat4 25).symm

/-- The prescribed last physical radial is the literal receiver marked
product. Ordinary receiver labels biject precisely to the 71 true products. -/
def dp1OrigRadEquiv2039 : LP 1≃DP1Rad2039 where
  toFun l:=if h:l.val<71 then .inl (dp1OrigRecvEquiv2039 ⟨l.val,h⟩) else .inr ()
  invFun
    | .inl q=>⟨(dp1OrigRecvEquiv2039.symm q).val,by
        have h: (dp1OrigRecvEquiv2039.symm q).val<71:=(dp1OrigRecvEquiv2039.symm q).isLt
        change (dp1OrigRecvEquiv2039.symm q).val<72
        omega⟩
    | .inr _=>⟨71,by decide⟩
  left_inv:=by
    intro l
    by_cases h:l.val<71
    · simp only [dif_pos h,Equiv.symm_apply_apply]
    · apply Fin.ext
      have hlt:l.val<72:=l.isLt
      simp only [dif_neg h]
      omega
  right_inv:=by
    intro q
    rcases q with q|u
    · simp only [dif_pos (show (dp1OrigRecvEquiv2039.symm q).val<71 from
        (dp1OrigRecvEquiv2039.symm q).isLt),Equiv.apply_symm_apply]
    · cases u
      rfl

def dp1OrigFactors2039 (point:DP1Var2039→ℂ) : V4LocalFactors 1 where
  X l a:=dp1XVal2039 point (dp1OrigSrcEquiv2039 l) a
  Y l b:=dp1YVal2039 point (dp1OrigSrcEquiv2039 l) b
  RX l a:=dp1ReceiverX2039 (dp1OrigRecvEquiv2039 l) a
  RY l b:=dp1ReceiverY2039 (dp1OrigRecvEquiv2039 l) b
  sameX:=by intro l l' _ same;change false=true at same;cases same
  sameY:=by intro l l' b b' _ _ same;change false=true at same;cases same

/-- Every semantic velocity is one original physical label. No ordinary
A appears in DISTINCT. Tail private B uses owner0 (source marked B0);
private A is only the actual receiver owner1, marked B0. -/
def dp1OrigCorrLabel2039 : DP1Corr2039→LCorr 1
  | .inl (l,b)=>.inl (dp1OrigSrcEquiv2039.symm l,b)
  | .inr (.inl (t,b))=>.inr (.inr (.inl (.inr (t,0),b)))
  | .inr (.inr (.inl (i,c,b)))=>.inr (.inr (.inl (.inl (i,c),b)))
  | .inr (.inr (.inr (c,a)))=>.inr (.inr (.inr ⟨(.inl (1,c),a),by decide⟩))

/-- Actual source products read exactly the row-major tail and ordinary-B
free coordinate of the literal original. -/
theorem dp1OrigFreeRead2039 (point:DP1Var2039→ℂ):
    (dp1FullFreeActual2039 point).submatrix dp1OrigSrcEquiv2039 dp1OrigFreeEquiv2039=
      v4localA 1 (dp1OrigFactors2039 point):=by
  ext l u
  have eq:dp1RankEquiv2039 (dp1OrigFreeEquiv2039 u)=(smFlat3 19).symm u:=by
    simp [dp1OrigFreeEquiv2039]
  change MvPolynomial.eval point (dp1PolyAFull2039 (dp1OrigSrcEquiv2039 l)
    (dp1RankEquiv2039 (dp1OrigFreeEquiv2039 u)))=_
  rw [eq]
  change MvPolynomial.eval point
      (dp1PolyX2039 (dp1OrigSrcEquiv2039 l) (v4localFreeA 1 u)*
        dp1PolyY2039 (dp1OrigSrcEquiv2039 l) (v4localFreeB 1 u))=_
  rw [map_mul]
  rfl

theorem dp1OrigRadMarkRead2039 (j:LD 1):
    ((dp1OrigD2039 j).1=1 ∧ (dp1OrigD2039 j).2=0)↔j.val=v4lCp 1*(v4lt 1).width:=by
  change ((dp1OrigD2039 j).1=1 ∧ (dp1OrigD2039 j).2=0)↔j.val=4
  have eqA:(dp1OrigD2039 j).1.val=j.val/4:=rfl
  have eqB:(dp1OrigD2039 j).2.val=j.val%4:=rfl
  constructor
  · intro ⟨ha,hb⟩
    have hvA:((dp1OrigD2039 j).1).val=1:=congrArg Fin.val ha
    have hvB:((dp1OrigD2039 j).2).val=0:=congrArg Fin.val hb
    rw [eqA] at hvA
    rw [eqB] at hvB
    omega
  · intro h
    constructor <;> apply Fin.ext
    · rw [eqA,h]
    · rw [eqB,h]

theorem dp1OrigRadRead2039 (point:DP1Var2039→ℂ):
    dp1RadMatrix2039.submatrix dp1OrigRadEquiv2039 dp1OrigD2039=
      v4localB 1 (dp1OrigFactors2039 point):=by
  classical
  ext l j
  by_cases h:l.val<71
  · simp only [Matrix.submatrix_apply,dp1OrigRadEquiv2039,Equiv.coe_fn_mk,dif_pos h,dp1RadMatrix2039,
      v4localB,dp1OrigFactors2039]
    rfl
  · change dp1RadMatrix2039 (if h':l.val<71 then .inl (dp1OrigRecvEquiv2039 ⟨l.val,h'⟩) else .inr ())
      (dp1OrigD2039 j)=(if h':l.val<71 then
      (dp1OrigFactors2039 point).RX ⟨l.val,h'⟩ (v4localRecvA 1 j)*
        (dp1OrigFactors2039 point).RY ⟨l.val,h'⟩ (v4localRecvB 1 j)
      else if j.val=v4lCp 1*(v4lt 1).width then 1 else 0)
    rw [dif_neg h,dif_neg h]
    change (if (dp1OrigD2039 j).1=1 ∧ (dp1OrigD2039 j).2=0 then (1:ℂ) else 0)=_
    exact if_congr (dp1OrigRadMarkRead2039 j) rfl rfl

theorem dp1OrigCorrRead2039 (point:DP1Var2039→ℂ) (h:DP1Corr2039):
    (dp1ActualC2039 point h).submatrix dp1OrigSrcEquiv2039 dp1OrigD2039=
      v4localCorr 1 (dp1OrigFactors2039 point) (dp1OrigCorrLabel2039 h):=by
  classical
  ext l j
  rcases h with ⟨l',b⟩|⟨t,b⟩|⟨i,c,b⟩|⟨c,a⟩
  · have eq:dp1OrigSrcEquiv2039 l=l'↔l=dp1OrigSrcEquiv2039.symm l':=by
      constructor
      · intro h;rw [←h,Equiv.symm_apply_apply]
      · intro h;rw [h,Equiv.apply_symm_apply]
    change (if dp1OrigSrcEquiv2039 l=l' then (if (dp1OrigD2039 j).2=b then
        dp1XVal2039 point l' (dp1OrigD2039 j).1 else 0) else 0)=
      (if l=dp1OrigSrcEquiv2039.symm l' then dp1XVal2039 point (dp1OrigSrcEquiv2039
        (dp1OrigSrcEquiv2039.symm l')) (dp1OrigD2039 j).1*
          (if (dp1OrigD2039 j).2=b then 1 else 0) else 0)
    rw [Equiv.apply_symm_apply]
    by_cases hl:dp1OrigSrcEquiv2039 l=l' <;> by_cases hb:(dp1OrigD2039 j).2=b <;>
      simp [hl,eq, hb]
  · change (if (dp1OrigD2039 j).1=0 ∧ (dp1OrigD2039 j).2=b then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1TailLift2039 t)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) 0 else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1TailLift2039 t)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) 0)*
          (if (dp1OrigD2039 j).1=0 ∧ (dp1OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · change (if (dp1OrigD2039 j).1=dp1MarkLift2039 i ∧ (dp1OrigD2039 j).2=b then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1MarkLift2039 i)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c) else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) (dp1MarkLift2039 i)*
        dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c))*
          (if (dp1OrigD2039 j).1=dp1MarkLift2039 i ∧ (dp1OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · have eq:((dp1OrigD2039 j).2=0)↔(dp1OrigD2039 j).2.val=0:=by
      exact ⟨fun h=>congrArg Fin.val h,Fin.ext⟩
    change (if (dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2=0 then
      dp1XVal2039 point (dp1OrigSrcEquiv2039 l) 1*dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c) else 0)=
      (dp1XVal2039 point (dp1OrigSrcEquiv2039 l) 1*dp1YVal2039 point (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 c))*
        (if (dp1OrigD2039 j).1=a ∧ (dp1OrigD2039 j).2.val=0 then 1 else 0)
    simp only [eq]
    split <;> simp

/-- Exact original local pair1 (mathematical source-only pending checks).
No artificial witness type or numeric substitute for V4LocalWitness. -/
theorem v4_local_pair1_distinct_structural2039 : V4LocalWitness 1:=by
  obtain ⟨point,onto⟩:=dp1SemanticAmbient2039
  let D:=dp1OrigFactors2039 point
  have sem:=augmentMatrix_formula_of_surjective (dp1FullFreeActual2039 point)
    dp1RadMatrix2039 (dp1ActualC2039 point) onto
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full
    dp1OrigSrcEquiv2039.symm dp1OrigD2039.symm dp1OrigFreeEquiv2039.symm
    dp1OrigRadEquiv2039.symm dp1OrigCorrLabel2039
    (v4localA 1 D) (v4localB 1 D) (v4localCorr 1 D)
    (dp1FullFreeActual2039 point) dp1RadMatrix2039 (dp1ActualC2039 point)
  · intro i j
    have read:=congrFun (congrFun (dp1OrigFreeRead2039 point)
      (dp1OrigSrcEquiv2039.symm i)) (dp1OrigFreeEquiv2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro i j
    have read:=congrFun (congrFun (dp1OrigRadRead2039 point)
      (dp1OrigRadEquiv2039.symm i)) (dp1OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro h i j
    have read:=congrFun (congrFun (dp1OrigCorrRead2039 point h)
      (dp1OrigSrcEquiv2039.symm i)) (dp1OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · exact sem

#print axioms dp1OrigFreeRead2039
#print axioms dp1OrigRadMarkRead2039
#print axioms dp1OrigRadRead2039
#print axioms dp1OrigCorrRead2039
#print axioms v4_local_pair1_distinct_structural2039
end
end RectangularH3.FBOriginalV24
