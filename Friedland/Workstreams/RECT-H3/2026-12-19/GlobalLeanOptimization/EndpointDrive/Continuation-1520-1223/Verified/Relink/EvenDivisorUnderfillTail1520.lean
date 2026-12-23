import EvenDivisorUnderfillPhysical1520
import EvenDivisorMarkedReindex1520
import EvenDivisorMarkedTailConsume1520
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Actual local underfilled, nonaligned case of §§6.159–160 with at
least one remaining marked row. The interpolating rank of exactly
R+2 rows per marked point is obtained from the literal marked frame
and transported to the same raw quotient. Its actual kernel is then
eliminated by the N further ordinary points.
The conclusion is a local kernel elimination, not the whole
2s-plane GridSpan of §6.161: the earlier-partner kernel and physical
Eq24 identification must still be supplied on the same full record. -/
theorem underfill_generic_tail1520 {l q v k R f N:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hR:0<R) (hk:0<k)
    (hm:q*l+v=k+2*(R+f)) (hLen:(R+2)*(q*l+v)<k*l)
    (hN:l+(k-1)/2≤q*l+v+N) (hBudget:k*l≤(R+2)*(q*l+v)+2*N) :
    let B:=k+R+f
    let m:=q*l+v
    ∃ u:ℕ, Generic (fun z:PCoords1302 B k→ℂ=>
      Generic (fun p:NormalRaw1442 m l B→ℂ=>
        Generic (fun t:Fin m→ℂ => ∃ w:Fin (R+f)→Fin m→ℂ,
          let Y:Matrix (Fin B) (Fin m) ℂ:=fun b i=>normalRawY1442 p i b
          let ζ:=normalRawZ1442 p
          let A:Submodule ℂ (Form1442 l k):=markedResidual1520
            ((paperRawQuotientTests1405 t ζ Y w u (rawP1302 z)).submatrix
              (activeTestRows1520 R f m) id)
          Function.Injective t ∧ Function.Surjective Y.mulVec ∧ (∀ j,Y.mulVec (w j)=0) ∧
          Generic (fun a:NormalRaw1442 N l B→ℂ=>
            prefixSolution1442 A (evenPencilBlock1442 (rawP1302 z) 0).mulVecLin
              (evenPencilBlock1442 (rawP1302 z) 1).mulVecLin
              (normalRawZ1442 a) (normalRawY1442 a) N=⊥)))) := by
  classical
  dsimp only
  let B:=k+R+f
  let m:=q*l+v
  obtain ⟨e,Wm,hE,t,ζ,ht,ht0,hζ,Y,w,P,u,hY,hw,hMom,hRank⟩:=
    underfill_actual_marked_frame1520 hl hq hv hvl hR hm hLen
  have hCard:Fintype.card (PaperRows1405 e (R+f) (reservedWidths1520 Wm f))=B:=by
    simp only [PaperRows1405,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    rw [reservedWidths_sum1520 Wm f]
    unfold B
    omega
  let eR:Fintype.card (PaperRows1405 e (R+f) (reservedWidths1520 Wm f)) = B:=hCard
  let re:(PaperRows1405 e (R+f) (reservedWidths1520 Wm f))≃Fin B:=Fintype.equivFinOfCardEq eR
  let sel:=activeTestRows1520 R f m
  obtain ⟨p0,htP,hYP,hwP,hRP⟩:=marked_reindex_witness1520 re sel t ζ Y w u P ht hY hw hRank
  have hOrd (h:Fin 2)(i:Fin m):∃ j:PaperTestRows1405 R m,sel j=(.inl h,i):=⟨(.inl h,i),rfl⟩
  have hb:k<B:=by unfold B;omega
  have hBudget':k*l≤Fintype.card (PaperTestRows1405 R m)+2*N := by
    simp [PaperTestRows1405,Fintype.card_prod,Fintype.card_sum,m]
    rw [Nat.add_comm 2 R]
    exact hBudget
  exact ⟨u,generic_marked_tail_consume1520 sel hOrd p0 w u htP hYP hwP hRP hk hb hN hBudget'⟩

#print axioms underfill_generic_tail1520
end
end RectangularH3.EvenDivisor
