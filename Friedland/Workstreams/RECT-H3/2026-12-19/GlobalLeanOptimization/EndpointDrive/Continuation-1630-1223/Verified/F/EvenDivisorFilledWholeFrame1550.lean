import FourWholeCheckSchedule1405
import EvenDivisorActiveInj1550
import EvenDivisorSelectedInj1550
import FourOrdinaryPaperBasis1405
import FourPaperMarkedFrame1405
import EvenDivisorActiveRows1520
import EvenDivisorSelectedPhysicalFrame1520
namespace RectangularH3.Four.V24
open Matrix MvPolynomial RectangularH3.EvenDivisor
open scoped BigOperators Matrix
noncomputable section

/-- The complete actual marked frame for the nonaligned underfilled
case of §6.159. The f prior-partner marks are reserved in the same
source Y, and only R+2 rows per point are selected. No duplicated
variable or independent recipient configuration. -/
theorem filled_whole_partner_frame1550 {l q v k R f:ℕ}
    (_hl:0<l) (hq:0<q) (hvl:v<l) (hR:0<R) (hk:R+2≤k)
    (hm:q*l+v=k+2*(R+f)) (hCap:k≤q*(R+2)) :
    ∃ e:ℕ, ∃ Wm:Fin R→ℕ,
      e+(∑j,Wm j)=k+R ∧ 2≤e ∧
      ∃ (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∃ (Y:Matrix (PaperRows1405 e (R+f) (reservedWidths1520 Wm f)) (Fin (q*l+v)) ℂ)
        (w:Fin (R+f)→Fin (q*l+v)→ℂ)
        (P:Matrix (Fin k) (Fin 2×PaperRows1405 e (R+f) (reservedWidths1520 Wm f)) ℂ)
        (u:ℕ),
        Function.Surjective Y.mulVec ∧
        (∀x i,Y x i=paperP1302 t (paperRowNat1405 (reservedWidths1520 Wm f) x) (t i)) ∧
        (∀ j,Y.mulVec (w j)=0) ∧
        (∀ j i x n,n-1≤paperMarkNat1405 e (reservedWidths1520 Wm f) j →
          markedMoment1405 t Y w n j i x =
            if paperRowNat1405 (reservedWidths1520 Wm f) x≤paperMarkNat1405 e (reservedWidths1520 Wm f) j ∧
              paperMarkNat1405 e (reservedWidths1520 Wm f) j-paperRowNat1405 (reservedWidths1520 Wm f) x<n
            then t i^(n-1-(paperMarkNat1405 e (reservedWidths1520 Wm f) j-paperRowNat1405 (reservedWidths1520 Wm f) x)) else 0) ∧
        Function.Injective ((paperRawQuotientTests1405 t ζ Y w u P).submatrix
          (activeTestRows1520 R f (q*l+v)) id).mulVec := by
  classical
  obtain ⟨W,col,t,ζ,hW,hTotal,ht,ht0,hζ,hKill⟩:=
    whole_check_schedule1405 hq hvl (by omega : 0<R+2) hk hCap
  obtain ⟨ρ,e,hE,hOrd,hMax⟩:=paper_mark_budget1405 (b:=k+R) (k:=k) hR W (by omega) (.inl hTotal)
  let Wm:=fun j=>W (markedIdx1405 (ρ j))
  let WAll:=reservedWidths1520 Wm f
  have hE' : e+(∑j,Wm j)=k+R:=hE
  have hM : e+(∑j,WAll j)+(R+f)=q*l+v := by
    rw [show (∑j,WAll j)=(∑j,Wm j)+f from reservedWidths_sum1520 Wm f,hm]
    omega
  have hD:0<R+f:=by omega
  have h0:WAll ⟨0,hD⟩=Wm ⟨0,hR⟩:=reservedWidths_left1520 Wm ⟨0,hR⟩
  have hMaxAll : ∀j,WAll j≤WAll ⟨0,hD⟩ := by
    intro j
    rw [h0]
    refine Fin.addCases ?_ ?_ j
    · intro a
      rw [show WAll (Fin.castAdd f a)=Wm a from reservedWidths_left1520 Wm a]
      exact hMax a
    · intro a
      rw [show WAll (Fin.natAdd R a)=1 from reservedWidths_right1520 Wm a]
      have hh:0<W (markedIdx1405 (ρ ⟨0,hR⟩)):=(hW _).1
      change 1≤W (markedIdx1405 (ρ ⟨0,hR⟩))
      omega
  let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
  let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  have hIdeal : Function.Injective ((paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f (q*l+v)) id).mulVec :=
    active_desired_inj1550 W col t ζ ρ hOrd hKill
  obtain ⟨Y,w,hY,hYread,hw,hMom⟩:=paper_marked_frame1405 WAll hM t ht
  obtain ⟨hInit,hLater,hSelf⟩:=paper_marked_shape_core1405 hD WAll hMaxAll t (markedMoment1405 t Y w) hMom
  choose C₀ hC using fun h:Fin 2=>paperP_initial_vector_combo1405 t (show e≤q*l+v by omega) (V₀ h)
  have hOrd' (h:Fin 2) (i:Fin (q*l+v)) (r:Fin k):
      (∑ s:Fin e,C₀ h s r*Y (.inl s) i)=∑s:Fin e,t i^s.val*V₀ h s r := by
    simpa only [hYread,paperRowNat1405] using hC h i r
  obtain ⟨P,hRank⟩:=paper_selected_quotient_inj1550 (activeTestRows1520 R f (q*l+v))
    t ζ ht0 Y w C₀ V₀ V hOrd' hInit hLater hSelf hIdeal
  have hsum:(∑j,Wm j)=∑j:Fin R,W (markedIdx1405 j):=Equiv.sum_comp ρ (fun j=>W (markedIdx1405 j))
  have htot:=ordinary_marked_sum1405 W
  change (∑j,W j)=W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)+(∑j:Fin R,W (markedIdx1405 j)) at htot
  rw [←hsum,hTotal] at htot
  have he:2≤e:=by
    have h1:0<W (ordinaryIdx1405 0):=(hW _).1
    have h2:0<W (ordinaryIdx1405 1):=(hW _).1
    omega
  exact ⟨e,Wm,hE',he,t,ζ,ht,ht0,hζ,Y,w,P,WAll ⟨0,hD⟩+1,hY,hYread,hw,hMom,hRank⟩


#print axioms filled_whole_partner_frame1550
end
end RectangularH3.Four.V24
