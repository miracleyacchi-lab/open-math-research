import QROriginalOwnedCoreV5_2039
import FBOwnerRowsInImagesV3

/- Exact actual row-owner and shared-support interfaces for the broad
   physical row chart. Source only pending actual selected provider check.
   Uses the shared FA wrapper as the sole row polynomial definition. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A literal raw owner arm x*dY+dX*y is an actual column combination of
    paperRawArms2135. The radial columns get coefficient zero. -/
theorem fbActualArmRange2039 {a b r:ℕ} {O K:Type}
    (mark:K→Fin r) (i:K) (u:QRRawS2039 a b r O→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (dx:Fin a→ℂ) (dy:Fin b→ℂ) :
    (fun e=> ((Matrix.of fun (_:Unit) t=>eval u (qrOwnerPoly2039 mark i dx dy t))*N) () e)
      ∈ (N.transpose*paperRawArms2135 u (mark i)).mulVecLin.range := by
  classical
  let X:=paperRawX1716 u (mark i)
  let Y:=paperRawY1716 u (mark i)
  let T : Matrix (Fin a×Fin b) (Fin r⊕(Fin a⊕Fin b)) ℂ:=paperRawArms2135 u (mark i)
  change (fun e=>((Matrix.of fun (_:Unit) t=>eval u (qrOwnerPoly2039 mark i dx dy t))*N) () e)
    ∈ (N.transpose*T).mulVecLin.range
  have colA:∀ (k:Fin a×Fin b) j,T k (.inr (.inl j))=if k.1=j then Y k.2 else 0:=by
    intro k j
    rfl
  have colB:∀ (k:Fin a×Fin b) j,T k (.inr (.inr j))=if k.2=j then X k.1 else 0:=by
    intro k j
    rfl
  obtain ⟨v,hv⟩:=FBOriginalV24.projected_ownerRow_in_arm_columns T N X Y dx dy colA colB
  let P:Matrix Unit (Fin a×Fin b) ℂ:=Matrix.of fun _ t=>eval u (qrOwnerPoly2039 mark i dx dy t)
  have er:(fun t=>P () t)=FBOriginalV24.ownerRow X Y dx dy:=by
    funext t
    exact qrOwnerPoly_eval2039 mark i dx dy u t
  have read:=FBOriginalV24.row_mul_eq_transpose_mulVec P N ()
  rw [er] at read
  exact ⟨v,hv.trans read.symm⟩

/-- Every actual shared x_i*y_j crossing belongs to both marked owner
    images. Its polynomial value is exactly one true owner arm in each
    orientation (set the other direction zero). -/
theorem fbActualSharedRangeFirst2039 {a b r:ℕ} {O K:Type}
    (mark:K→Fin r) (i j:K) (u:QRRawS2039 a b r O→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) :
    (fun e=>((Matrix.of fun (_:Unit) t=>eval u (qrSharedPoly2039 mark i j t))*N) () e)
      ∈ (N.transpose*paperRawArms2135 u (mark i)).mulVecLin.range := by
  have eq:(Matrix.of fun (_:Unit) t=>eval u (qrSharedPoly2039 mark i j t))=
      (Matrix.of fun (_:Unit) t=>eval u (qrOwnerPoly2039 mark i (fun _=>0)
        (paperRawY1716 u (mark j)) t)) := by
    ext w t
    simp [qrSharedPoly_eval2039,qrOwnerPoly_eval2039]
  rw [eq]
  exact fbActualArmRange2039 mark i u N _ _

theorem fbActualSharedRangeSecond2039 {a b r:ℕ} {O K:Type}
    (mark:K→Fin r) (i j:K) (u:QRRawS2039 a b r O→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) :
    (fun e=>((Matrix.of fun (_:Unit) t=>eval u (qrSharedPoly2039 mark i j t))*N) () e)
      ∈ (N.transpose*paperRawArms2135 u (mark j)).mulVecLin.range := by
  have eq:(Matrix.of fun (_:Unit) t=>eval u (qrSharedPoly2039 mark i j t))=
      (Matrix.of fun (_:Unit) t=>eval u (qrOwnerPoly2039 mark j
        (paperRawX1716 u (mark i)) (fun _=>0) t)) := by
    ext w t
    simp [qrSharedPoly_eval2039,qrOwnerPoly_eval2039]
  rw [eq]
  exact fbActualArmRange2039 mark j u N _ _

/-- Actual full two-sided owned-row inclusion for the literal indexed
    roster, allowing arbitrary per-row frozen direction coefficients. -/
theorem fbActualOwnedRows2039 {a b r:ℕ} {O K R B J:Type}
    [Fintype B] [Fintype R] [Fintype J]
    (mark:K↪Fin r) (peer:K→J↪K) (other:∀ i j,peer i j≠i)
    (idx:K→((B⊕R)⊕(J⊕J))↪HighRealRows2227 K R B)
    (yy:∀ i b,idx i (.inl (.inl b))=.inl (i,b))
    (xx:∀ i r,idx i (.inl (.inr r))=.inr (.inl (r,i)))
    (ll:∀ i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (tt:∀ i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),(other i j).symm⟩))
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) (i:K) :
    let A:=((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N
    ((Matrix.of fun e l=>A (idx i l) e):Matrix (Fin (a*b-r)) ((B⊕R)⊕(J⊕J)) ℂ).mulVecLin.range ≤
      (N.transpose*paperRawArms2135 u (mark i)).mulVecLin.range := by
  classical
  dsimp only
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change (fun e=>(((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N) (idx i l) e)
    ∈ (N.transpose*paperRawArms2135 u (mark i)).mulVecLin.range
  rcases l with (b|r)|(j|j)
  · erw [yy]
    exact fbActualArmRange2039 mark i u N (dl i b) (yl i b)
  · erw [xx]
    exact fbActualArmRange2039 mark i u N (dr r i) (yr r i)
  · erw [ll]
    exact fbActualSharedRangeSecond2039 mark (peer i j) i u N
  · erw [tt]
    exact fbActualSharedRangeFirst2039 mark i (peer i j) u N

/-- The precise matrix-shaped raw mixed-cell identity used in original
    Low690/Image697. Same F and same Label; no common private directions. -/
theorem fbSharedSupportMatrixRead2039 {a b r:ℕ} {O K R B J:Type}
    (mark:K↪Fin r) (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*M=paperLiteralSupport1550 F) (o:J→HighOff2227 K) :
    let A:=((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N
    (A*M).submatrix (fun j=>Sum.inr (Sum.inr (o j))) _root_.id =
      (high_mixed_cell_probe2227 (fun j=>(mark (o j).val.1,mark (o j).val.2))).map
        (eval (Sum.elim u F)) := by
  classical
  dsimp only
  let ur:PaperRawPairVars1716 a b r O→ℂ:=u
  let fr:PaperRawFVars1716 a b r→ℂ:=F
  let xy:J→Fin r×Fin r:=fun j=>(mark (o j).val.1,mark (o j).val.2)
  let S:Matrix J (Fin r) ℂ:=Matrix.of fun j h=>∑t:Fin a×Fin b,
    paperRawX1716 ur (xy j).1 t.1*paperRawY1716 ur (xy j).2 t.2*fr (h,t)
  have raw:=high_mixed_cell_read2227 xy ur fr
  have direct:(((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N*M).submatrix
        (fun j=>Sum.inr (Sum.inr (o j))) _root_.id=S := by
    rw [Matrix.mul_assoc,same]
    ext j h
    change (∑t:Fin a×Fin b,eval u (qrSharedPoly2039 mark (o j).val.1 (o j).val.2 t)*fr (h,t))=_
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun z:ℂ=>z*fr (h,t)) (qrSharedPoly_eval2039 mark (o j).val.1 (o j).val.2 u t)
  exact direct.trans raw.symm

/-- Literal actual mixed probe rows for ANY flexible private record values.
    This is a replacement of only the old high_raw_shared_support_read
    identity, not a change to its ordered mixed probe or physical support. -/
theorem fbActualSharedSupportRead2039 {a b r:ℕ} {O K R B J:Type}
    (mark:K↪Fin r) (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (u:QRRawS2039 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (S:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*S=paperLiteralSupport1550 F) (o:J→HighOff2227 K) :
    let A:=((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N
    (fun j=>(A*S).row (.inr (.inr (o j)))) =
      ((high_mixed_cell_probe2227 (fun j=>(mark (o j).val.1,mark (o j).val.2))).map
        (eval (Sum.elim u F))).row := by
  classical
  dsimp only
  have h:=fbSharedSupportMatrixRead2039 mark dl yl dr yr u F N S same o
  exact congrArg Matrix.row h


#print axioms fbSharedSupportMatrixRead2039
#print axioms fbActualArmRange2039
#print axioms fbActualSharedRangeFirst2039
#print axioms fbActualSharedRangeSecond2039
#print axioms fbActualOwnedRows2039
#print axioms fbActualSharedSupportRead2039
end RectangularH3.PaperPencil
