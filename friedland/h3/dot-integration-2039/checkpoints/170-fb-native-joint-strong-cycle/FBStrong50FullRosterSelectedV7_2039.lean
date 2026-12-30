import FBFlexibleStrong50SelectedV6_2039

/- The full-roster scalar strong50 is precisely the second half of original
   Sharp699 theorem 1730. The independently supplied same-peak strict w<L
   is the only output needed from original bank-free strong49. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial
noncomputable section
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := instFintypeMarkPairArm_sharp699 a b r
noncomputable local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (HighOff2227 K) := instFintypeHighOff2227OfDecidableEq_cycle703 K
noncomputable local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (HighRealRows2227 K R B) := instFintypeHighRealRows2227OfDecidableEq_cycle703 K R B

theorem fbStrong50FullRoster2039 {a b c r h mu p0 w p:ℕ}
    (hr:0<r)(ab:r≤a*b)(cr:c≤r)(br:b≤r)(ka:h+1≤a)(kb:h+1≤b)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(pc:p0≤c)(wp:w≤p)(pe:p≤a*b-r)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (E0:0<a*b-r)(top:r=expected a b c)(a7:7≤a)(abOrd:a≤b)(edge:a+b-2+5≤c)(big:2*h≤w)
    (wL:w<a+b-2)
    (mark:Fin (h+1)↪Fin r)
    (offer:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=Fin (a-(h+1))) (B:=Fin (b-(h+1))) mark) :
    1+r*w-c*p+(h+1)*(a+b-2-w)*(p-w)≤p*(a*b-r-p):=by
  classical
  let E:=a*b-r
  let L:=a+b-2
  let D:=1+r*w-c*p
  let k:=h+1
  have kh:k=h+1:=rfl
  have la:L+2=a+b:=by dsimp [L];omega
  let B:=Fin (b-k);let R:=Fin (a-k)
  let peer:Fin k→Fin h↪Fin k:=fun i=>i.succAboveEmb
  have ho(i:Fin k)(j:Fin h):peer i j≠i:=Fin.succAbove_ne _ _
  obtain ⟨idx,_,_,iy,ix,il,it,_⟩:=high_exactly_shared_roster2227 (B:=B) (R:=R) peer ho
  let rem:=L-w
  let rows:=Fintype.card (HighRealRows2227 (Fin k) R B)
  have rowCard:rows=k*(L-h):=by
    unfold rows HighRealRows2227
    erw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,high_offdiag_card2227]
    simp only [Fintype.card_fin,R,B]
    rw [show L-h=(b-k)+(a-k)+(k-1) by omega]
    ring
  have count:k*rem≤rows:=rowCard ▸ Nat.mul_le_mul_left k (by dsimp only [rem];omega)
  have left:Fintype.card ((B⊕R)⊕(Fin h⊕Fin h))=rem+w:=by
    simp only [Fintype.card_sum,Fintype.card_fin,B,R,rem];omega
  let cc:=Fintype.card (Fin p→Fin E)
  have cc0:0<cc:=Fintype.card_pos_iff.mpr ⟨fun _=>⟨0,E0⟩⟩
  have strong:=fbFlexibleSamePeakStrong502039
    ab cr hr bad mx pc pe fix mark peer ho idx iy ix il it cap peak ub att top a7 abOrd edge br big offer rem (rows-k*rem) (cc-1)
    left (by rw [Fintype.card_fin];change rows=k*rem+(rows-k*rem);omega) (by change cc=1+(cc-1);omega)
  simp only [Fintype.card_fin] at strong
  have ee:k*rem*p=k*rem*(p-w)+k*rem*w:=by rw [←Nat.mul_add,Nat.sub_add_cancel wp]
  have ee':k*w*rem=k*rem*w:=by ring
  rw [ee,ee'] at strong
  have s50:D+k*(L-w)*(p-w)≤p*(E-p):=by change 1+r*w-c*p+k*rem*(p-w)≤p*(a*b-r-p);omega
  exact s50
#print axioms fbStrong50FullRoster2039
end
end RectangularH3.PaperPencil
