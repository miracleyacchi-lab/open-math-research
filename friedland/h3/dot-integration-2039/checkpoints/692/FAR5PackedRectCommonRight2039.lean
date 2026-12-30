import FAR5PackedRectLiteralV52039
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace PackedRectLiteral2039
theorem valid_of_common_right2039 (D D0 : PackedRectLiteral2039) (m n k p : Nat)
    (h0 : D0.valid m n k p)
    (hb : D.base=D0.base) (hq : D.quotientBase=D0.quotientBase)
    (hr : D.right=D0.right) (hw : D.wideRight=D0.wideRight)
    (hs : D.shape m k)
    (hrem : ∀ i : Fin m,D.wideRem[i.val]! = spreadDigits p D.base n D.rem[i.val]!)
    (hquot : ∀ i : Fin m,D.wideQuotient[i.val]! = spreadDigits D.quotientBase D.base n D.quotient[i.val]!)
    (htest : ∀ i : Fin m,packedRowDot p k D.left[i.val]! (fun j:Fin k=>D.wideRight[j.val]!) =
       p*D.wideQuotient[i.val]!+D.wideRem[i.val]!) : D.valid m n k p := by
  unfold valid at h0 ⊢
  obtain ⟨_,hp,hB,hQ,cap,qcap,hc,_,_,_⟩:=h0
  refine ⟨hs,hp,?_,?_,?_,?_,?_,hrem,hquot,htest⟩
  · simpa only [hb] using hB
  · simpa only [hq] using hQ
  · simpa only [hb] using cap
  · simpa only [hb,hq] using qcap
  · simpa only [hb,hr,hw] using hc
#print axioms valid_of_common_right2039
end PackedRectLiteral2039
end FACombo.R5
