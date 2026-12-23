import EvenDivisorUnderfillActualSchedule1520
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
theorem underfill_actual_partner_frame1550 {l q v k R f:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hR:0<R)
    (hm:q*l+v=k+2*(R+f)) (hLen:(R+2)*(q*l+v)<k*l) :
    ∃ e:ℕ, ∃ Wm:Fin R→ℕ,
      e+(∑j,Wm j)=k+R ∧ 0<e ∧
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
        Function.Surjective ((paperRawQuotientTests1405 t ζ Y w u P).submatrix
          (activeTestRows1520 R f (q*l+v)) id).mulVec := by
  classical
  obtain ⟨W,col,t,ζ,hTotal,hTwo,ht,ht0,hζ,hSurj⟩:=
    underfill_actual_schedule1520 hl hq hv hvl (J:=R+2) (by omega) hLen
  obtain ⟨ρ,e,hE,hOrd,hMax⟩:=paper_mark_budget1405 (b:=k+R) (k:=k) hR W (by omega)
    (Or.inr ⟨by omega,hTwo _,hTwo _⟩)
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
      have hh:=hTwo (markedIdx1405 (ρ ⟨0,hR⟩))
      change 1≤W (markedIdx1405 (ρ ⟨0,hR⟩))
      omega
  let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
  let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  have hIdeal : Function.Surjective ((paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f (q*l+v)) id).mulVec :=
    active_desired_surj1520 W col t ζ ρ hOrd hSurj
  obtain ⟨Y,w,P,hY,hYread,hw,hMom,hRank⟩:=paper_selected_frame_surj1520 hD WAll hM hMaxAll
    (activeTestRows1520 R f (q*l+v)) t ζ ht ht0 V₀ V hIdeal
  have he : 0<e := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0<2) (hTwo _)) (hOrd 0)
  exact ⟨e,Wm,hE',he,t,ζ,ht,ht0,hζ,Y,w,P,WAll ⟨0,hD⟩+1,hY,hYread,hw,hMom,hRank⟩

#print axioms underfill_actual_partner_frame1550
end
end RectangularH3.Four.V24
