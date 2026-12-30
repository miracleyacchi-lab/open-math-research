import FBActualFlexibleRowsSelectedV5_2039
import SelectedActualFlexibleV4Core2039

/- Source-only adaptation of the exact accepted original Lowest/Pair proofs.
   Pinned original Low690 and Image697 SHA checked by the generator.
   ONLY the private row family and its owner-image / raw shared-support
   readout are generalized; all actual gain, joint routing, and rank
   arguments are literal original proof code. No arbitrary raw bank. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace RectangularH3.PaperPencil
open LinearMap Module Submodule Matrix MvPolynomial
noncomputable section
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
noncomputable local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (HighRealRows2227 K R B) := instDecidableEqHighRealRows2227_low690 K R B

theorem fbFlexibleTwoSidedJoint2039
    {h a b r:ℕ}{K B R O:Type}[Fintype K][Fintype B][Fintype R][Fintype O]
    [DecidableEq K][DecidableEq B][DecidableEq R]
    (mark:K↪Fin r)(peer:K→Fin h↪K)(other:∀i j,peer i j≠i)
    (idx:K→(B⊕R)⊕(Fin h⊕Fin h)↪HighRealRows2227 K R B)
    (hi:∀i y,idx i (.inl (.inl y))=.inl (i,y))
    (hj:∀i x,idx i (.inl (.inr x))=.inr (.inl (x,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩))
    (dl:K→B→Fin a→ℂ)(yl:K→B→Fin b→ℂ)(dr:R→K→Fin a→ℂ)(yr:R→K→Fin b→ℂ)(u:QRRawS2039 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*M=paperLiteralSupport1550 F)
    (pair:∀i:K,2*h≤((high_mixed_cell_probe2227
        (Sum.elim (fun j:Fin h=>(mark (peer i j),mark i)) (fun j:Fin h=>(mark i,mark (peer i j))))).map
      (eval (Sum.elim u F))).rank):
    let A:=((qrFullOwnedPoly2039 mark dl yl dr yr).map (eval u))*N
    (∀i,range (Matrix.of (fun (z:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>A (idx i l) z)).mulVecLin≤
      range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
    Function.Injective ((highJointBlockPoly2227 idx A).map (eval (fun t=>M t.1 t.2))).mulVec:=by
  classical
  intro A
  refine ⟨fbActualOwnedRows2039 mark peer other idx hi hj hl hr dl yl dr yr u N,?_⟩
  apply (high_joint_tangent_injective2227 idx A M).mpr
  intro v global localEq
  apply high_one_sided_joint_direct2227 peer other idx hi hj hl hr v _ global
  intro i hp
  let off:Fin h⊕Fin h→HighOff2227 K:=Sum.elim (fun j=>⟨(peer i j,i),other i j⟩)
    (fun j=>⟨(i,peer i j),Ne.symm (other i j)⟩)
  let P:Matrix (Fin h⊕Fin h) (Fin r) ℂ:=(A*M).submatrix (fun j=>idx i (.inr j)) _root_.id
  have imp:(fun j:Fin h⊕Fin h=>idx i (.inr j))=(fun j=>Sum.inr (Sum.inr (off j))):=by
    funext j;rcases j with j|j
    · exact hl i j
    · exact hr i j
  let probes:Fin h⊕Fin h→Fin r×Fin r:=Sum.elim (fun j=>(mark (peer i j),mark i)) (fun j=>(mark i,mark (peer i j)))
  have pp:(fun j=> (mark (off j).val.1,mark (off j).val.2))=probes:=by funext j;cases j <;> rfl
  have B0:=fbSharedSupportMatrixRead2039 mark dl yl dr yr u F N M same off
  erw [pp] at B0
  have exactMatrix:P=(high_mixed_cell_probe2227 probes).map (eval (Sum.elim u F)):=by
    dsimp only [P];rw [imp];exact B0
  have bound:2*h≤P.rank:=by rw [exactMatrix];exact pair i
  have li:LinearIndependent ℂ P.row:=by
    apply linearIndependent_iff_card_le_finrank_span.mpr;unfold Set.finrank
    rw [←Matrix.rank_eq_finrank_span_row]
    simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using bound
  have z:∑q:Fin h⊕Fin h,v i (.inr q) • P.row q=0:=by
    funext t
    have zz:=localEq i t
    simp only [Fintype.sum_sum_type,hp,mul_zero,Finset.sum_const_zero,zero_add] at zz
    simpa only [Fintype.sum_sum_type,Pi.zero_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,P,Matrix.submatrix_apply,Matrix.row,Matrix.mul_apply,id_eq,mul_comm (v i _)] using zz
  have kill:=Fintype.linearIndependent_iff.mp li (fun q=>v i (.inr q)) z
  exact fun j=>kill (.inr j)

theorem fbFlexibleLowArmJoint2039
    {h a b r:ℕ}{K B R O:Type}[Fintype K][Fintype B][Fintype R][Fintype O]
    [DecidableEq K][DecidableEq B][DecidableEq R]
    (mark:K↪Fin r)(peer:K→Fin h↪K)(other:∀i j,peer i j≠i)
    (idx:K→(B⊕R)⊕(Fin h⊕Fin h)↪HighRealRows2227 K R B)
    (hi:∀i y,idx i (.inl (.inl y))=.inl (i,y))
    (hj:∀i x,idx i (.inl (.inr x))=.inr (.inl (x,i)))
    (hl:∀i j,idx i (.inr (.inl j))=.inr (.inr ⟨(peer i j,i),other i j⟩))
    (hr:∀i j,idx i (.inr (.inr j))=.inr (.inr ⟨(i,peer i j),Ne.symm (other i j)⟩))
    (dl:K→B→Fin a→ℂ)(yl:K→B→Fin b→ℂ)(dr:R→K→Fin a→ℂ)(yr:R→K→Fin b→ℂ)(u:QRRawS2039 a b r O→ℂ)(F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)(M:Matrix (Fin (a*b-r)) (Fin r) ℂ)
    (same:N*M=paperLiteralSupport1550 F)
    (flip:Bool)
    (gain:∀i:K,
      let W:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
      LinearIndependent ℂ (W.mkQ ∘ (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F))):
    let A:=((qrFullOwnedPoly2039 mark dl yl dr yr).map (eval u))*N
    (∀i,range (Matrix.of (fun (z:Fin (a*b-r))(l:(B⊕R)⊕(Fin h⊕Fin h))=>A (idx i l) z)).mulVecLin≤
      range (Nᵀ*paperRawArms2135 u (mark i)).mulVecLin) ∧
    Function.Injective ((highJointBlockPoly2227 idx A).map (eval (fun t=>M t.1 t.2))).mulVec:=by
  classical
  intro A
  refine ⟨fbActualOwnedRows2039 mark peer other idx hi hj hl hr dl yl dr yr u N,?_⟩
  let W(i:K):=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip (mark i) t u F))
  have rows (i:K)(sgn:Bool)(j:Fin h):
      (A*M).row (idx i (.inr (if sgn then Sum.inr j else Sum.inl j)))=
      paper724WholeSourceArm1635 sgn (mark i) (mark (peer i j)) u F:=by
    let off:Fin h→HighOff2227 K:=fun l=>if sgn then ⟨(i,peer i l),Ne.symm (other i l)⟩ else ⟨(peer i l,i),other i l⟩
    have eq:=fbSharedSupportMatrixRead2039 mark dl yl dr yr u F N M same off
    let ur:PaperRawPairVars1716 a b r O→ℂ:=u
    let fr:PaperRawFVars1716 a b r→ℂ:=F
    have raw:=high_mixed_cell_read2227 (fun l=>(mark (off l).val.1,mark (off l).val.2)) ur fr
    have read:=eq.trans raw
    funext t
    have one:=congrFun (congrFun read j) t
    cases sgn with
    | false => change (A*M) (idx i (.inr (.inl j))) t=_;erw [hl];exact one
    | true => change (A*M) (idx i (.inr (.inr j))) t=_;erw [hr];exact one
  apply paper724_either_local_full_arm_quotient_generates_actual_joint_injectivity1720 peer other idx hi hj hl hr A M W flip
  · intro i j;rw [rows];exact subset_span ⟨mark (peer i j),rfl⟩
  · intro i
    have eq:(fun j:Fin h=>(A*M).row (idx i (.inr (if flip then Sum.inl j else Sum.inr j))))=
        (fun j:Fin h=>paper724WholeSourceArm1635 (!flip) (mark i) (mark (peer i j)) u F):=by
      funext j;cases flip
      · exact rows i true j
      · exact rows i false j
    rw [eq];exact gain i
#print axioms fbFlexibleTwoSidedJoint2039
#print axioms fbFlexibleLowArmJoint2039
end
end RectangularH3.PaperPencil
