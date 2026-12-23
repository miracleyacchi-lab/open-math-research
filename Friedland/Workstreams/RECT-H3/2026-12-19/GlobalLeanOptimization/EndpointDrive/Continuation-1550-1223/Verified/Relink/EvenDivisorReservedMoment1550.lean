import EvenDivisorPartnerFrameTwo1550
namespace RectangularH3.Four.V24
open Matrix RectangularH3.EvenDivisor
open scoped BigOperators Matrix
noncomputable section

/-- At exponent two the divided difference reduces to Ydiag(t)w
on the actual source kernel, including the original diagonal. -/
theorem markedMoment_two1550 {I:Type*} {m D:ℕ}
    (t:Fin m→ℂ) (Y:Matrix I (Fin m) ℂ) (w:Fin D→Fin m→ℂ)
    (hw:∀ j,Y.mulVec (w j)=0) (j:Fin D) (i:Fin m) (x:I):
    markedMoment1405 t Y w 2 j i x=(Y.mulVec (fun h=>t h*w j h)) x := by
  have h0:=congrFun (hw j) x
  unfold Matrix.mulVec dotProduct at h0 ⊢
  unfold markedMoment1405
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,pow_one,pow_zero,one_mul,mul_one]
  calc
    _=∑ h,(t i*(Y x h*w j h)+Y x h*(t h*w j h)) := by
      apply Finset.sum_congr rfl;intro h _;ring
    _=_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum,h0];simp

def reservedRow1550 {e R f:ℕ} (W:Fin R→ℕ) :
    Fin f ↪ PaperRows1405 e (R+f) (reservedWidths1520 W f) :=
  ⟨fun j=>.inr ⟨Fin.natAdd R j,⟨0,by rw [reservedWidths_right1520];decide⟩⟩,
    by intro a b h
       have h1:=congrArg (fun x:PaperRows1405 e (R+f) (reservedWidths1520 W f)=>
         Sum.elim (fun _=>0) (fun y=>y.1.val) x) h
       apply Fin.ext; simp at h1;omega⟩

theorem reservedRow_pred1550 {e R f:ℕ} (W:Fin R→ℕ) (j:Fin f) :
    paperRowNat1405 (reservedWidths1520 W f) (reservedRow1550 (e:=e) W j)+1=
    paperMarkNat1405 e (reservedWidths1520 W f) (Fin.natAdd R j) := by
  change paperOffset1405 e _ _+0+1=paperOffset1405 e _ _+_
  rw [reservedWidths_right1520]

/-- The reserved predecessor coordinates have literal unit first
moments; active marks have zero there, as does the constant row for
all marks. No independently chosen weights are introduced. -/
theorem reserved_first_moment1550 {e R f m:ℕ} (W:Fin R→ℕ)
    (he:2≤e) (t:Fin m→ℂ)
    (Y:Matrix (PaperRows1405 e (R+f) (reservedWidths1520 W f)) (Fin m) ℂ)
    (w:Fin (R+f)→Fin m→ℂ)
    (hm:0<m) (hw:∀ j,Y.mulVec (w j)=0)
    (hMom:∀ j i x n,n-1≤paperMarkNat1405 e (reservedWidths1520 W f) j →
          markedMoment1405 t Y w n j i x =
            if paperRowNat1405 (reservedWidths1520 W f) x≤paperMarkNat1405 e (reservedWidths1520 W f) j ∧
              paperMarkNat1405 e (reservedWidths1520 W f) j-paperRowNat1405 (reservedWidths1520 W f) x<n
            then t i^(n-1-(paperMarkNat1405 e (reservedWidths1520 W f) j-paperRowNat1405 (reservedWidths1520 W f) x)) else 0) :
    (∀ j, Y.mulVec (fun h=>t h*w (Fin.natAdd R j) h)=
      fun x=>if x=reservedRow1550 (e:=e) W j then 1 else 0) ∧
    (∀ (j:Fin R) (a:Fin f),(Y.mulVec (fun h=>t h*w (Fin.castAdd f j) h)) (reservedRow1550 (e:=e) W a)=0) ∧
    (∀ j,(Y.mulVec (fun h=>t h*w j h)) (.inl ⟨0,by omega⟩)=0) := by
  classical
  let V:=reservedWidths1520 W f
  have hBound (j:Fin (R+f)):2≤paperMarkNat1405 e V j:=by
    have hh:=paper_offset_ge1405 (e:=e) V j
    unfold paperMarkNat1405
    omega
  have hRead (j:Fin (R+f)) (x:PaperRows1405 e (R+f) V):
      (Y.mulVec (fun h=>t h*w j h)) x=
      if paperRowNat1405 V x+1=paperMarkNat1405 e V j then 1 else 0 := by
    have h2:2-1≤paperMarkNat1405 e (reservedWidths1520 W f) j:=by
      change 2-1≤paperMarkNat1405 e V j
      have hh:=hBound j
      omega
    rw [←markedMoment_two1550 t Y w hw j ⟨0,hm⟩ x,hMom j ⟨0,hm⟩ x 2 h2]
    change (if paperRowNat1405 V x≤paperMarkNat1405 e V j ∧
      paperMarkNat1405 e V j-paperRowNat1405 V x<2
      then t ⟨0,hm⟩^(2-1-(paperMarkNat1405 e V j-paperRowNat1405 V x)) else 0)=_
    have hdis:=paper_row_mark_disjoint1405 V x j
    by_cases h:paperRowNat1405 V x+1=paperMarkNat1405 e V j
    · have hle:paperRowNat1405 V x≤paperMarkNat1405 e V j:=by omega
      have hh:paperMarkNat1405 e V j-paperRowNat1405 V x=1:=by omega
      rw [if_pos ⟨hle,by omega⟩,if_pos h,hh];norm_num
    · have hn:¬(paperRowNat1405 V x≤paperMarkNat1405 e V j ∧
          paperMarkNat1405 e V j-paperRowNat1405 V x<2):=by omega
      rw [if_neg hn,if_neg h]
  refine ⟨?_,?_,?_⟩
  · intro j
    funext x
    rw [hRead,←reservedRow_pred1550 (e:=e) W j]
    have heq:paperRowNat1405 V x+1=paperRowNat1405 V (reservedRow1550 (e:=e) W j)+1 ↔ x=reservedRow1550 (e:=e) W j := by
      constructor
      · intro h
        exact paper_row_nat_inj1405 V (by omega)
      · rintro rfl;rfl
    change (if paperRowNat1405 V x+1=paperRowNat1405 V (reservedRow1550 (e:=e) W j)+1 then (1:ℂ) else 0)=
      if x=reservedRow1550 (e:=e) W j then 1 else 0
    by_cases hx:x=reservedRow1550 (e:=e) W j
    · rw [if_pos (heq.mpr hx),if_pos hx]
    · rw [if_neg (fun hh=>hx (heq.mp hh)),if_neg hx]
  · intro j a
    rw [hRead]
    have hlt : Fin.castAdd f j<Fin.natAdd R a := by
      change j.val<R+a.val
      omega
    have hh:=paper_mark_before1405 (e:=e) V hlt
    have hrow:paperRowNat1405 V (reservedRow1550 (e:=e) W a)=paperOffset1405 e V (Fin.natAdd R a):=rfl
    rw [hrow]
    simp only [if_neg (by omega : paperOffset1405 e V (Fin.natAdd R a)+1≠paperMarkNat1405 e V (Fin.castAdd f j))]
  · intro j
    rw [hRead]
    change (if 0+1=paperMarkNat1405 e V j then (1:ℂ) else 0)=0
    simp [show 0+1≠paperMarkNat1405 e V j by have:=hBound j;omega]
#print axioms markedMoment_two1550
#print axioms reservedRow_pred1550
#print axioms reserved_first_moment1550
end
end RectangularH3.Four.V24
