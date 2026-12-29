import Cycle703
namespace RectangularH3.SharedSpine
end RectangularH3.SharedSpine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighOff2227 K) := by
  unfold RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial RectangularH3.SharedSpine
noncomputable section

theorem cycle704
    {a b c r h mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (br:b≤r)(ka:h+1≤a)(kb:h+1≤b)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (E0:0<a*b-r)(top:r=expected a b c)(a7:7≤a)(abOrd:a≤b)(edge:a+b-2+5≤c)(small:w<2*h)(len:2*(h+1)-3+h≤a+b-2)
    (mark:Fin (h+1)↪Fin r)
    (offer:∀q:MvPolynomial (HighRealRows2227 (Fin (h+1)) (Fin (a-(h+1))) (Fin (b-(h+1)))×Fin (a*b-r)) ℂ,q≠0→
      ∃(dy:Fin (h+1)→Fin (b-(h+1))→Fin b→ℂ)(dx:Fin (a-(h+1))→Fin a→ℂ)(v:HighS2135 a b r (Fin (r-c))→ℂ)
        (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
      (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧ Function.Injective N.mulVec ∧
      range N.mulVecLin=ker (highRadial2135 (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
      eval (fun t=>((high_real_alias_poly2227 mark dy dx).map (eval v)*N) t.1 t.2) q≠0):
    let E:=a*b-r;let L:=a+b-2;let D:=1+r*w-c*p
    D+(h+1)*(L-w-(h-Bank29.count30 h (w/2)))*(p-w)≤p*(E-p):=by
  classical
  intro E L D
  let k:=h+1
  have kh:k=h+1:=rfl
  have la:L+2=a+b:=by dsimp [L];omega
  let t:=Bank29.count30 h (w/2)
  have tw : 2*t≤w := by
    dsimp only [t,Bank29.count30]
    omega
  have th : t≤h:=by omega
  let B:=Fin (b-k);let R:=Fin (a-k)
  let X:=Fin (h-t)
  have gr : Bank29.Good30 h t := Bank29.graphAll48 (by omega : w/2≤h)
  let peer:Fin k→(Fin t⊕X)↪Fin k:=fun i=>⟨Bank29.step30 h t i,fun x y=>(gr.1 i x).2 y⟩
  have ho(i:Fin k)(j:Fin t⊕X):peer i j≠i:=(gr.1 i j).1
  obtain ⟨idx,_,_,iy,ix,il,it,_⟩:=high_exactly_shared_roster2227 (B:=B) (R:=R) peer ho
  let rem:=L-w-(h-t)
  let rows:=Fintype.card (HighRealRows2227 (Fin k) R B)
  have rowCard:rows=k*(L-h):=by
    unfold rows HighRealRows2227
    erw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,high_offdiag_card2227]
    simp only [Fintype.card_fin,R,B]
    rw [show L-h=(b-k)+(a-k)+(k-1) by omega]
    ring
  have count:k*rem≤rows:=by
    rw [rowCard]
    exact Nat.mul_le_mul_left k (by dsimp only [rem];omega)
  have left:Fintype.card (((B⊕R)⊕(Fin t⊕Fin t))⊕X)=rem+w:=by
    simp only [Fintype.card_sum,Fintype.card_fin,B,R,X,rem];omega
  let cc:=Fintype.card (Fin p→Fin E)
  have cc0:0<cc:=Fintype.card_pos_iff.mpr ⟨fun _=>⟨0,E0⟩⟩
  have strong:=restricted703
    ab cr hr bad mx pc pe fix mark peer ho gr.2 idx iy ix il it cap peak ub att top a7 abOrd edge br tw offer rem (rows-k*rem) (cc-1)
    left (by rw [Fintype.card_fin];change rows=k*rem+(rows-k*rem);omega) (by change cc=1+(cc-1);omega)
  simp only [Fintype.card_fin] at strong
  have ee:k*rem*p=k*rem*(p-w)+k*rem*w:=by rw [←Nat.mul_add,Nat.sub_add_cancel wp]
  have ee':k*w*rem=k*rem*w:=by ring
  rw [ee,ee'] at strong
  change 1+r*w-c*p+k*rem*(p-w)≤p*(a*b-r-p)
  omega
#print axioms cycle704
end
end RectangularH3.PaperPencil
