import FBV4DistinctPair9AmbientCompoundV2_2039
import FBV4LocalOriginalTemplateV5_2039
import FBV4SubfamilyIntoFullLocal
import FBSameMarkedFlattenV2_2039

/- SOURCE ONLY. Final semantic-to-original transport for exact DISTINCT
pair9 (a27, width4/4, 78 ordinary labels each, fixed receiver owner1).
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

def dp9OrigSrcEquiv2039 : LOsrc 9≃DP9Label2039 :=
  Fintype.equivOfCardEq ((Fintype.card_fin 78).trans dp9LabelCard2039.symm)
def dp9OrigRecvEquiv2039 : LOdst 9≃DP9ReceiverLabel2039 :=
  Fintype.equivOfCardEq ((Fintype.card_fin 78).trans dp9ReceiverCard2039.symm)

def dp9OrigFreeEquiv2039 : LU 9≃DP9Nonleader2039 :=
  (smFlat3 21).symm.trans dp9RankEquiv2039.symm
def dp9OrigD2039 : LD 9≃DP9D2039 := (smFlat4 27).symm

/-- The prescribed last physical radial is the literal receiver marked
product. Ordinary receiver labels biject precisely to the 78 true products. -/
def dp9OrigRadEquiv2039 : LP 9≃DP9Rad2039 where
  toFun l:=if h:l.val<78 then .inl (dp9OrigRecvEquiv2039 ⟨l.val,h⟩) else .inr ()
  invFun
    | .inl q=>⟨(dp9OrigRecvEquiv2039.symm q).val,by
        have h: (dp9OrigRecvEquiv2039.symm q).val<78:=(dp9OrigRecvEquiv2039.symm q).isLt
        change (dp9OrigRecvEquiv2039.symm q).val<79
        omega⟩
    | .inr _=>⟨78,by decide⟩
  left_inv:=by
    intro l
    by_cases h:l.val<78
    · simp only [dif_pos h,Equiv.symm_apply_apply]
    · apply Fin.ext
      have hlt:l.val<79:=l.isLt
      simp only [dif_neg h]
      omega
  right_inv:=by
    intro q
    rcases q with q|u
    · simp only [dif_pos (show (dp9OrigRecvEquiv2039.symm q).val<78 from
        (dp9OrigRecvEquiv2039.symm q).isLt)]
      change Sum.inl (dp9OrigRecvEquiv2039 (dp9OrigRecvEquiv2039.symm q))=Sum.inl q
      rw [Equiv.apply_symm_apply]
    · cases u
      rfl

def dp9OrigFactors2039 (point:DP9Var2039→ℂ) : V4LocalFactors 9 where
  X l a:=dp9XVal2039 point (dp9OrigSrcEquiv2039 l) a
  Y l b:=dp9YVal2039 point (dp9OrigSrcEquiv2039 l) b
  RX l a:=dp9ReceiverX2039 (dp9OrigRecvEquiv2039 l) a
  RY l b:=dp9ReceiverY2039 (dp9OrigRecvEquiv2039 l) b
  sameX:=by intro l l' _ same;change false=true at same;cases same
  sameY:=by intro l l' b b' _ _ same;change false=true at same;cases same

/-- Every semantic velocity is one original physical label. No ordinary
A appears in DISTINCT. Tail private B uses owner0 (source marked B0);
private A is only the actual receiver owner1, marked B0. -/
def dp9OrigCorrLabel2039 : DP9Corr2039→LCorr 9
  | .inl (l,b)=>.inl (dp9OrigSrcEquiv2039.symm l,b)
  | .inr (.inl (t,b))=>.inr (.inr (.inl (.inr (t,⟨0,by decide⟩),b)))
  | .inr (.inr (.inl (i,c,b)))=>.inr (.inr (.inl (.inl (i,c),b)))
  | .inr (.inr (.inr (c,a)))=>.inr (.inr (.inr ⟨(.inl (1,c),a),by change (1:Nat)=1 ∧ 1=1;exact ⟨rfl,rfl⟩⟩))

/-- Actual source products read exactly the row-major tail and ordinary-B
free coordinate of the literal original. -/
theorem dp9OrigFreeRead2039 (point:DP9Var2039→ℂ):
    (dp9FullFreeActual2039 point).submatrix dp9OrigSrcEquiv2039 dp9OrigFreeEquiv2039=
      v4localA 9 (dp9OrigFactors2039 point):=by
  ext l u
  have eq:dp9RankEquiv2039 (dp9OrigFreeEquiv2039 u)=(smFlat3 21).symm u:=by
    change dp9RankEquiv2039 (dp9RankEquiv2039.symm ((smFlat3 21).symm u))=(smFlat3 21).symm u
    exact dp9RankEquiv2039.apply_symm_apply _
  have eA:dp9TailLift2039 ((smFlat3 21).symm u).1=v4localFreeA 9 u:=by
    apply Fin.ext
    rfl
  have eB:dp9OrdLift2039 ((smFlat3 21).symm u).2=v4localFreeB 9 u:=by
    apply Fin.ext
    change u.val%3+1=1+u.val%3
    omega
  change MvPolynomial.eval point (dp9PolyAFull2039 (dp9OrigSrcEquiv2039 l)
    (dp9RankEquiv2039 (dp9OrigFreeEquiv2039 u)))=_
  rw [eq]
  change MvPolynomial.eval point
      (dp9PolyX2039 (dp9OrigSrcEquiv2039 l) (dp9TailLift2039 ((smFlat3 21).symm u).1)*
        dp9PolyY2039 (dp9OrigSrcEquiv2039 l) (dp9OrdLift2039 ((smFlat3 21).symm u).2))=_
  rw [eA,eB]
  exact map_mul _ _ _

theorem dp9OrigRadMarkRead2039 (j:LD 9):
    ((dp9OrigD2039 j).1=1 ∧ (dp9OrigD2039 j).2=0)↔j.val=v4lCp 9*(v4lt 9).width:=by
  change ((dp9OrigD2039 j).1=1 ∧ (dp9OrigD2039 j).2=0)↔j.val=4
  have eqA:(dp9OrigD2039 j).1.val=j.val/4:=rfl
  have eqB:(dp9OrigD2039 j).2.val=j.val%4:=rfl
  constructor
  · intro ⟨ha,hb⟩
    have hvA:((dp9OrigD2039 j).1).val=1:=congrArg Fin.val ha
    have hvB:((dp9OrigD2039 j).2).val=0:=congrArg Fin.val hb
    rw [eqA] at hvA
    rw [eqB] at hvB
    omega
  · intro h
    constructor <;> apply Fin.ext
    · change (dp9OrigD2039 j).1.val=1
      rw [eqA,h]
    · change (dp9OrigD2039 j).2.val=0
      rw [eqB,h]

theorem dp9OrigRadRead2039 (point:DP9Var2039→ℂ):
    dp9RadMatrix2039.submatrix dp9OrigRadEquiv2039 dp9OrigD2039=
      v4localB 9 (dp9OrigFactors2039 point):=by
  classical
  ext l j
  by_cases h:l.val<78
  · have hh:l.val<v4lNr 9:=h
    rw [Matrix.submatrix_apply,v4localB,dif_pos hh]
    have er:dp9OrigRadEquiv2039 l=.inl (dp9OrigRecvEquiv2039 ⟨l.val,h⟩):=by
      change (if h':l.val<78 then (Sum.inl (dp9OrigRecvEquiv2039 ⟨l.val,h'⟩):DP9Rad2039) else Sum.inr ())=_
      rw [dif_pos h]
    calc
      dp9RadMatrix2039 (dp9OrigRadEquiv2039 l) (dp9OrigD2039 j)=
          dp9RadMatrix2039 (Sum.inl (dp9OrigRecvEquiv2039 ⟨l.val,h⟩)) (dp9OrigD2039 j):=
        congrArg (fun q:DP9Rad2039=>dp9RadMatrix2039 q (dp9OrigD2039 j)) er
      _ = _ := rfl
  · change dp9RadMatrix2039 (if h':l.val<78 then .inl (dp9OrigRecvEquiv2039 ⟨l.val,h'⟩) else .inr ())
      (dp9OrigD2039 j)=(if h':l.val<78 then
      (dp9OrigFactors2039 point).RX ⟨l.val,h'⟩ (v4localRecvA 9 j)*
        (dp9OrigFactors2039 point).RY ⟨l.val,h'⟩ (v4localRecvB 9 j)
      else if j.val=v4lCp 9*(v4lt 9).width then 1 else 0)
    rw [dif_neg h,dif_neg h]
    change (if (dp9OrigD2039 j).1=1 ∧ (dp9OrigD2039 j).2=0 then (1:ℂ) else 0)=_
    exact if_congr (dp9OrigRadMarkRead2039 j) rfl rfl


#print axioms dp9OrigFreeRead2039
#print axioms dp9OrigRadMarkRead2039
#print axioms dp9OrigRadRead2039
end
end RectangularH3.FBOriginalV24


namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem dp9OrigCorrRead2039 (point:DP9Var2039→ℂ) (h:DP9Corr2039):
    (dp9ActualC2039 point h).submatrix dp9OrigSrcEquiv2039 dp9OrigD2039=
      v4localCorr 9 (dp9OrigFactors2039 point) (dp9OrigCorrLabel2039 h):=by
  classical
  ext l j
  rcases h with ⟨l',b⟩|⟨t,b⟩|⟨i,c,b⟩|⟨c,a⟩
  · have eq:dp9OrigSrcEquiv2039 l=l'↔l=dp9OrigSrcEquiv2039.symm l':=by
      constructor
      · intro h;rw [←h,Equiv.symm_apply_apply]
      · intro h;rw [h,Equiv.apply_symm_apply]
    change (if dp9OrigSrcEquiv2039 l=l' then (if (dp9OrigD2039 j).2=b then
        dp9XVal2039 point l' (dp9OrigD2039 j).1 else 0) else 0)=
      (if l=dp9OrigSrcEquiv2039.symm l' then dp9XVal2039 point (dp9OrigSrcEquiv2039
        (dp9OrigSrcEquiv2039.symm l')) (dp9OrigD2039 j).1*
          (if (dp9OrigD2039 j).2=b then 1 else 0) else 0)
    rw [Equiv.apply_symm_apply]
    by_cases hl:dp9OrigSrcEquiv2039 l=l'
    · have hr:=eq.mp hl
      rw [if_pos hl,if_pos hr]
      by_cases hb:(dp9OrigD2039 j).2=b
      · simp only [if_pos hb,mul_one]
      · simp only [if_neg hb,mul_zero]
    · have hr:l≠dp9OrigSrcEquiv2039.symm l':=fun z=>hl (eq.mpr z)
      rw [if_neg hl,if_neg hr]
  · let pb:LPrivate 9:=.inr (t,⟨0,by decide⟩)
    have lab:dp9OrigCorrLabel2039 (.inr (.inl (t,b)))=.inr (.inr (.inl (pb,b))):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 9 pb=dp9TailLift2039 t:=by apply Fin.ext;rfl
    have eb:v4localPrivateB 9 pb=(0:DP9B2039):=by apply Fin.ext;rfl
    have eo:v4localPrivateOwner 9 pb=(0:DP9A2039):=by apply Fin.ext;rfl
    rw [ea,eb,eo]
    change (if (dp9OrigD2039 j).1=0 ∧ (dp9OrigD2039 j).2=b then
      dp9XVal2039 point (dp9OrigSrcEquiv2039 l) (dp9TailLift2039 t)*
        dp9YVal2039 point (dp9OrigSrcEquiv2039 l) 0 else 0)=
      (dp9XVal2039 point (dp9OrigSrcEquiv2039 l) (dp9TailLift2039 t)*
        dp9YVal2039 point (dp9OrigSrcEquiv2039 l) 0)*
          (if (dp9OrigD2039 j).1=0 ∧ (dp9OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · let pb:LPrivate 9:=.inl (i,c)
    have lab:dp9OrigCorrLabel2039 (.inr (.inr (.inl (i,c,b))))=.inr (.inr (.inl (pb,b))):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 9 pb=dp9MarkLift2039 i:=by apply Fin.ext;rfl
    have eb:v4localPrivateB 9 pb=dp9OrdLift2039 c:=by
      apply Fin.ext
      change 1+c.val=c.val+1
      omega
    have eo:v4localPrivateOwner 9 pb=dp9MarkLift2039 i:=by apply Fin.ext;rfl
    rw [ea,eb,eo]
    change (if (dp9OrigD2039 j).1=dp9MarkLift2039 i ∧ (dp9OrigD2039 j).2=b then
      dp9XVal2039 point (dp9OrigSrcEquiv2039 l) (dp9MarkLift2039 i)*
        dp9YVal2039 point (dp9OrigSrcEquiv2039 l) (dp9OrdLift2039 c) else 0)=
      (dp9XVal2039 point (dp9OrigSrcEquiv2039 l) (dp9MarkLift2039 i)*
        dp9YVal2039 point (dp9OrigSrcEquiv2039 l) (dp9OrdLift2039 c))*
          (if (dp9OrigD2039 j).1=dp9MarkLift2039 i ∧ (dp9OrigD2039 j).2=b then 1 else 0)
    split <;> simp
  · let pb:LPrivate 9:=.inl (⟨1,by decide⟩,c)
    have good:(v4lt 9).marked=1 ∧ (v4localPrivateOwner 9 pb).val=v4lCp 9:=by
      change (1:Nat)=1 ∧ 1=1
      exact ⟨rfl,rfl⟩
    have lab:dp9OrigCorrLabel2039 (.inr (.inr (.inr (c,a))))=.inr (.inr (.inr ⟨(pb,a),good⟩)):=rfl
    rw [lab,v4localCorr]
    have ea:v4localPrivateA 9 pb=(1:DP9A2039):=by apply Fin.ext;rfl
    have eb:v4localPrivateB 9 pb=dp9OrdLift2039 c:=by
      apply Fin.ext
      change 1+c.val=c.val+1
      omega
    rw [ea,eb]
    have eq:((dp9OrigD2039 j).2=0)↔(dp9OrigD2039 j).2.val=0:=by
      constructor
      · intro h
        exact congrArg Fin.val h
      · intro h
        apply Fin.ext
        exact h
    change (if (dp9OrigD2039 j).1=a ∧ (dp9OrigD2039 j).2=0 then
      dp9XVal2039 point (dp9OrigSrcEquiv2039 l) 1*dp9YVal2039 point (dp9OrigSrcEquiv2039 l) (dp9OrdLift2039 c) else 0)=
      (dp9XVal2039 point (dp9OrigSrcEquiv2039 l) 1*dp9YVal2039 point (dp9OrigSrcEquiv2039 l) (dp9OrdLift2039 c))*
        (if (dp9OrigD2039 j).1=a ∧ (dp9OrigD2039 j).2.val=0 then 1 else 0)
    by_cases hj:(dp9OrigD2039 j).1=a ∧ (dp9OrigD2039 j).2=0
    · have hj':(dp9OrigD2039 j).1=a ∧ (dp9OrigD2039 j).2.val=0:=⟨hj.1,eq.mp hj.2⟩
      rw [if_pos hj,if_pos hj',mul_one]
    · have hj':¬((dp9OrigD2039 j).1=a ∧ (dp9OrigD2039 j).2.val=0):=fun h=>hj ⟨h.1,eq.mpr h.2⟩
      rw [if_neg hj,if_neg hj',mul_zero]


#print axioms dp9OrigCorrRead2039
end
end RectangularH3.FBOriginalV24


namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Exact original local pair9 (mathematical source-only pending checks).
No artificial witness type or numeric substitute for V4LocalWitness. -/
theorem v4_local_pair9_distinct_structural2039 : V4LocalWitness 9:=by
  obtain ⟨point,onto⟩:=dp9SemanticAmbient2039
  let D:=dp9OrigFactors2039 point
  have sem:=augmentMatrix_formula_of_surjective (dp9FullFreeActual2039 point)
    dp9RadMatrix2039 (dp9ActualC2039 point) onto
  refine ⟨D,?_⟩
  apply v4_actual_subfamily_into_full
    dp9OrigSrcEquiv2039.symm dp9OrigD2039.symm dp9OrigFreeEquiv2039.symm
    dp9OrigRadEquiv2039.symm dp9OrigCorrLabel2039
    (v4localA 9 D) (v4localB 9 D) (v4localCorr 9 D)
    (dp9FullFreeActual2039 point) dp9RadMatrix2039 (dp9ActualC2039 point)
  · intro i j
    have read:=congrFun (congrFun (dp9OrigFreeRead2039 point)
      (dp9OrigSrcEquiv2039.symm i)) (dp9OrigFreeEquiv2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro i j
    have read:=congrFun (congrFun (dp9OrigRadRead2039 point)
      (dp9OrigRadEquiv2039.symm i)) (dp9OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · intro h i j
    have read:=congrFun (congrFun (dp9OrigCorrRead2039 point h)
      (dp9OrigSrcEquiv2039.symm i)) (dp9OrigD2039.symm j)
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using read
  · exact sem


#print axioms v4_local_pair9_distinct_structural2039
end
end RectangularH3.FBOriginalV24
