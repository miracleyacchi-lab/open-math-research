import FBActualFlexibleRows2039
import FBActualMixedCellJoint

/- Physical full-rank two-h probe, actual indexed roster, and flexible
   shared-support identity give the original joint injectivity without
   imposing a common dx on all ordinary A-arm rows. Source-only. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The exact original polynomial joint evaluates to the generic routed
    numerical matrix, with no condition on private values. -/
theorem fbHighJointEval2039 {Q I P S E H:Type} [Fintype E]
    [Fintype I] [Fintype P] [Fintype S] [DecidableEq I] [DecidableEq Q]
    (idx:I→(P⊕S)↪Q) (A:Matrix Q E ℂ) (F:Matrix E H ℂ) :
    ((highJointBlockPoly2227 idx A).map (eval fun t=>F t.1 t.2)) =
      FBOriginalV24.routedJoint (fun i=>idx i) (fun i h l=>(A*F) (idx i l) h) := by
  classical
  ext row col
  rcases row with q|ih
  · by_cases hx:idx col.1 col.2=q <;> simp [highJointBlockPoly2227,FBOriginalV24.routedJoint,hx]
  · by_cases hx:col.1=ih.1
    · have hy:ih.1=col.1:=hx.symm
      simp [highJointBlockPoly2227,FBOriginalV24.routedJoint,hx,hy,Matrix.mul_apply]
    · have hy:ih.1≠col.1:=Ne.symm hx
      simp [highJointBlockPoly2227,FBOriginalV24.routedJoint,hx,hy]

/-- Literal two-h row rank sufficient for original joint injection.
    Uses the real xy cells and the same raw support matrix G=N*Label. -/
theorem fbActualPairedJoint2039 {a b r h:ℕ} {O K R B:Type}
    [Fintype K] [Fintype B] [Fintype R]
    [DecidableEq K] [DecidableEq (HighRealRows2227 K R B)]
    (mark:K↪Fin r) (peer:K→Fin h↪K) (other:∀ i j,peer i j≠i)
    (idx:K→((B⊕R)⊕(Fin h⊕Fin h))↪HighRealRows2227 K R B)
    (yy:∀ i b,idx i (.inl (.inl b))=.inl (i,b))
    (xx:∀ i r,idx i (.inl (.inr r))=.inr (.inl (r,i)))
    (ll:∀ i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (tt:∀ i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),(other i j).symm⟩))
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (u:HighS2135 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ) (Label:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*Label=paperLiteralSupport1550 F)
    (probe:∀ i,2*h≤((high_mixed_cell_probe2227
      (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i))
                (fun j:Fin h=>(mark i,mark (peer i j))))).map (eval (Sum.elim u F))).rank) :
    let A:=((qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u))*N
    Function.Injective ((highJointBlockPoly2227 idx A).map
      (eval fun t=>Label t.1 t.2)).mulVec := by
  classical
  dsimp only
  rw [fbHighJointEval2039]
  let V:=(qrFullOwnedPoly2039 (O:=O) mark dl yl dr yr).map (eval u)
  let xy (i:K):Fin h⊕Fin h→Fin r×Fin r :=
    Sum.elim (fun j=>(mark (peer i j),mark i)) (fun j=>(mark i,mark (peer i j)))
  let Z (i:K):Matrix (Fin h⊕Fin h) (Fin a×Fin b) ℂ :=
    fun j t=>paperRawX1716 u (xy i j).1 t.1*paperRawY1716 u (xy i j).2 t.2
  apply FBOriginalV24.actual_mixed_cell_joint_injective (fun i=>idx i) V N Label
    (paperLiteralSupport1550 F) Z same
  · intro i p j l eq
    have own : i=j := by
      rcases p with b|r <;> rcases l with (b'|r')|(s|t)
      all_goals simp only [yy,xx,ll,tt] at eq
      all_goals try contradiction
      · exact congrArg Prod.fst (Sum.inl.inj eq)
      · exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj eq))
    subst j
    have eql : Sum.inl p=l := (idx i).injective eq
    rw [eql]
  · intro i j t
    rcases j with j|j
    · rw [ll]
      simp [V,Z,xy,qrFullOwnedPoly2039,qrSharedPoly_eval2039]
    · rw [tt]
      simp [V,Z,xy,qrFullOwnedPoly2039,qrSharedPoly_eval2039]
  · intro i
    have eq : Z i * paperLiteralSupport1550 F =
      ((high_mixed_cell_probe2227 (xy i)).map (eval (Sum.elim u F))) := by
      rw [high_mixed_cell_read2227]
      ext j t
      simp [Z,paperLiteralSupport1550,Matrix.mul_apply]
    rw [eq,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,←two_mul]
    exact probe i

#print axioms fbHighJointEval2039
#print axioms fbActualPairedJoint2039
end RectangularH3.PaperPencil
