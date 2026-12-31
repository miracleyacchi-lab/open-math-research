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
        (dp1OrigRecvEquiv2039.symm q).isLt)]
      change Sum.inl (dp1OrigRecvEquiv2039 (dp1OrigRecvEquiv2039.symm q))=Sum.inl q
      rw [Equiv.apply_symm_apply]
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
  | .inr (.inl (t,b))=>.inr (.inr (.inl (.inr (t,⟨0,by decide⟩),b)))
  | .inr (.inr (.inl (i,c,b)))=>.inr (.inr (.inl (.inl (i,c),b)))
  | .inr (.inr (.inr (c,a)))=>.inr (.inr (.inr ⟨(.inl (1,c),a),by change (1:Nat)=1 ∧ 1=1;exact ⟨rfl,rfl⟩⟩))

/-- Actual source products read exactly the row-major tail and ordinary-B
free coordinate of the literal original. -/
theorem dp1OrigFreeRead2039 (point:DP1Var2039→ℂ):
    (dp1FullFreeActual2039 point).submatrix dp1OrigSrcEquiv2039 dp1OrigFreeEquiv2039=
      v4localA 1 (dp1OrigFactors2039 point):=by
  ext l u
  have eq:dp1RankEquiv2039 (dp1OrigFreeEquiv2039 u)=(smFlat3 19).symm u:=by
    change dp1RankEquiv2039 (dp1RankEquiv2039.symm ((smFlat3 19).symm u))=(smFlat3 19).symm u
    exact dp1RankEquiv2039.apply_symm_apply _
  have eA:dp1TailLift2039 ((smFlat3 19).symm u).1=v4localFreeA 1 u:=by
    apply Fin.ext
    rfl
  have eB:dp1OrdLift2039 ((smFlat3 19).symm u).2=v4localFreeB 1 u:=by
    apply Fin.ext
    change u.val%3+1=1+u.val%3
    omega
  change MvPolynomial.eval point (dp1PolyAFull2039 (dp1OrigSrcEquiv2039 l)
    (dp1RankEquiv2039 (dp1OrigFreeEquiv2039 u)))=_
  rw [eq]
  change MvPolynomial.eval point
      (dp1PolyX2039 (dp1OrigSrcEquiv2039 l) (dp1TailLift2039 ((smFlat3 19).symm u).1)*
        dp1PolyY2039 (dp1OrigSrcEquiv2039 l) (dp1OrdLift2039 ((smFlat3 19).symm u).2))=_
  rw [eA,eB]
  exact map_mul _ _ _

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
    · change (dp1OrigD2039 j).1.val=1
      rw [eqA,h]
    · change (dp1OrigD2039 j).2.val=0
      rw [eqB,h]

theorem dp1OrigRadRead2039 (point:DP1Var2039→ℂ):
    dp1RadMatrix2039.submatrix dp1OrigRadEquiv2039 dp1OrigD2039=
      v4localB 1 (dp1OrigFactors2039 point):=by
  classical
  ext l j
  by_cases h:l.val<71
  · have hh:l.val<v4lNr 1:=h
    rw [Matrix.submatrix_apply,v4localB,dif_pos hh]
    have er:dp1OrigRadEquiv2039 l=.inl (dp1OrigRecvEquiv2039 ⟨l.val,h⟩):=by
      change (if h':l.val<71 then (Sum.inl (dp1OrigRecvEquiv2039 ⟨l.val,h'⟩):DP1Rad2039) else Sum.inr ())=_
      rw [dif_pos h]
    calc
      dp1RadMatrix2039 (dp1OrigRadEquiv2039 l) (dp1OrigD2039 j)=
          dp1RadMatrix2039 (Sum.inl (dp1OrigRecvEquiv2039 ⟨l.val,h⟩)) (dp1OrigD2039 j):=
        congrArg (fun q:DP1Rad2039=>dp1RadMatrix2039 q (dp1OrigD2039 j)) er
      _ = _ := rfl
  · change dp1RadMatrix2039 (if h':l.val<71 then .inl (dp1OrigRecvEquiv2039 ⟨l.val,h'⟩) else .inr ())
      (dp1OrigD2039 j)=(if h':l.val<71 then
      (dp1OrigFactors2039 point).RX ⟨l.val,h'⟩ (v4localRecvA 1 j)*
        (dp1OrigFactors2039 point).RY ⟨l.val,h'⟩ (v4localRecvB 1 j)
      else if j.val=v4lCp 1*(v4lt 1).width then 1 else 0)
    rw [dif_neg h,dif_neg h]
    change (if (dp1OrigD2039 j).1=1 ∧ (dp1OrigD2039 j).2=0 then (1:ℂ) else 0)=_
    exact if_congr (dp1OrigRadMarkRead2039 j) rfl rfl


#print axioms dp1OrigFreeRead2039
#print axioms dp1OrigRadMarkRead2039
#print axioms dp1OrigRadRead2039
end
end RectangularH3.FBOriginalV24
