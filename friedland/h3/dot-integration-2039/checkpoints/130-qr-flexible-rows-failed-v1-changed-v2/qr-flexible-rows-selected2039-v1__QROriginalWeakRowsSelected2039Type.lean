import QROriginalWeakRowsSelected2039

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
set_option Elab.async false
set_option maxHeartbeats 4000000
#check qrOwnerPoly_eval2039
#check qrSharedPoly_eval2039
#check qrOwnerPoly_ann2039
#check qrSharedPoly_ann_first2039
#check qrSharedPoly_ann_second2039
#check qrWeakRows_ann2039
#check qrOriginalOrbitToWeak2039
#check qrOriginalOrbit_B2_2039
#print axioms qrOwnerPoly_eval2039
#print axioms qrSharedPoly_eval2039
#print axioms qrOwnerPoly_ann2039
#print axioms qrSharedPoly_ann_first2039
#print axioms qrSharedPoly_ann_second2039
#print axioms qrWeakRows_ann2039
#print axioms qrOriginalOrbitToWeak2039
#print axioms qrOriginalOrbit_B2_2039

example {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    QRWeakSeed2039 (a:=a) (b:=b) (c:=c) (n:=n) (fun i=>mark i) :=
  qrOriginalOrbitToWeak2039 mark peer ho e seed

example {a b c r n:ℕ} {K R B J:Type}
    [Fintype K] [Fintype R] [Fintype B] [Fintype J]
    (hr:0<r) (hab:r≤a*b) (hcr:c≤r) (hE:0<a*b-r)
    (bad:¬RectangularH3.GridSpan a b c r)
    (mark:K↪Fin r) (peer:K→J↪K) (ho:∀i j,peer i j≠i)
    (e:Fin n≃(B⊕R)⊕J)
    (seed:QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c) (R:=R) (B:=B) mark) :
    ∃ mu p0 w p (mx:Fin (r+1)→ℕ),
      (∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,
        ((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu) ∧
      HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w ∧
      p0≤c ∧ w≤p ∧ p≤a*b-r ∧ p=a*b-r+r*w+r-mx 0 ∧
      (∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t) ∧
      (∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
        ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),
          ((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t) ∧
      1+r*w-c*p+(Fintype.card K*n)*(p-w)≤p*(a*b-r-p)+(Fintype.card K*w)*(p-w) := by
  simpa only [Fintype.card_fin] using qrOriginalOrbit_B2_2039 hr hab hcr hE bad mark peer ho e seed
end RectangularH3.PaperPencil
