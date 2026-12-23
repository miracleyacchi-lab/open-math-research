import FourPairedV24Actual1716
import FourPairedWidths1716
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- Exact finite-column consumer for the original physical paired
configuration. The ordinary rows and paired extras use the same
column labels, and the final test is at the actual last column.
All intervals have their true widths and total ≤ b. -/
theorem paired_v24_finite_checks1716 {b D k l δ:ℕ}
    (hb:b=k+D+1) (hδ:0<δ) (hδD:δ≤D) (hk:D+3≤k) (hl:D+3≤l)
    (hlm:l<b+D) (hEq:k*l=(b+D)*(D+2)+δ) (hSlack:2*δ+l≤3*D+3) :
    ∃ (W:Fin (D+2)→ℕ) (col:∀j,Fin (W j)→Fin k)
      (t:Fin (b+D-δ)→ℂ) (sel:Fin δ↪Fin (b+D-δ))
      (ζ:Fin (b+D-δ)→Fin l→ℂ) (ξ:Fin δ→Fin l→ℂ),
      (∑j,W j)≤b ∧ (∀j,W j=(b+D)/l+1∨W j=(b+D)/l+2) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧ (∀s,ξ s≠0) ∧
      Function.Injective (Matrix.of (fun i j=>ξ i (pairedTailIndex1550 (show δ≤l by omega) j))).mulVec ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0) →
        (∀j s,dotProduct (ξ s) (fun x=>∑r:Fin (W j),t (sel s)^r.val*X (col j r) x)=0) →
        (∀s,dotProduct (ξ s) (X ⟨k-1,by omega⟩)=0) → X=0 := by
  classical
  let m:=b+D
  let q:=m/l
  let v:=m%l
  obtain ⟨hq,hv,hvl,hm,hRight,hLeft⟩:=paired_root_budget1550 hb hδ hδD hk hl hlm hEq hSlack
  change 0<q at hq
  change 0<v at hv
  change v<l at hvl
  change m=q*l+v at hm
  have hE:k*l=(D+2)*(q*l+v)+δ:=by rw [←hm,mul_comm (D+2)];exact hEq
  obtain ⟨hWidth,hShape⟩:=paired_full_widths1716 (by omega) hq hv hvl (by omega:0<D+2)
    hδ (by omega) hE
  let W:Fin (D+2)→ℕ:=fun j=>intervalWidth1338 l (j.val*m) ((j.val+1)*m)
  have hW:((∑j,W j)≤b)∧∀j,W j=q+1∨W j=q+2:=by
    rw [←hm] at hWidth hShape
    exact ⟨hWidth.trans (by omega),hShape⟩
  have hCol(j:Fin (D+2)) (s:Fin (W j)):(j.val*m)/l+s.val<k:=by
    have hlt:j.val*m<(j.val+1)*m:=Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hEnd:(j.val+1)*m<k*l:=by
      have hmul:=Nat.mul_le_mul_right m (show j.val+1≤D+2 by omega)
      have hM: (D+2)*m+δ=k*l:=by rw [mul_comm];exact hEq.symm
      omega
    have hLast:=interval_last_column1338 (l:=l) hlt
    change (j.val*m)/l+(W j-1)=((j.val+1)*m-1)/l at hLast
    have hLastLt:((j.val+1)*m-1)/l<k:=
      (Nat.div_lt_iff_lt_mul (by omega:0<l)).mpr (by omega)
    have hs:=s.isLt
    omega
  let col(j:Fin (D+2)) (s:Fin (W j)):Fin k:=⟨j.val*m/l+s.val,hCol j s⟩
  obtain ⟨t,sel,ζ,ξ,hi,ht0,hζ,hξ,hTail,hKill⟩:=
    paired_v24_actual_interpolation1716 hb hδ hδD hk hl hlm hEq hSlack
  refine ⟨W,col,t,sel,ζ,ξ,hW.1,hW.2,hi,ht0,hζ,hξ,hTail,?_⟩
  intro X hOrd hExtra hFinal
  let X₀:ℕ→Fin l→ℂ:=fun i x=>if h:i<k then X ⟨i,h⟩ x else 0
  have hRead(j:Fin (D+2)) (a:ℂ):
      (fun x=>(intervalPoly1338 X₀ (j.val*m/l) (W j) x).eval a)=
        (fun x=>∑s:Fin (W j),a^s.val*X (col j s) x):=by
    funext x
    unfold intervalPoly1338
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro s _
    rw [eval_monomial]
    rw [show X₀ (j.val*m/l+s.val) x=X (col j s) x by exact dif_pos (hCol j s)]
    ring
  have hz:=hKill X₀ (fun i hi j=>by
    let h:Fin (D+2):=⟨i,hi⟩
    change dotProduct (ζ j) (fun x=>(intervalPoly1338 X₀ (h.val*m/l) (W h) x).eval (t j))=0
    rw [hRead]
    exact hOrd h j)
    (fun i hi s=>by
      let h:Fin (D+2):=⟨i,hi⟩
      change dotProduct (ξ s) (fun x=>(intervalPoly1338 X₀ (h.val*m/l) (W h) x).eval (t (sel s)))=0
      rw [hRead]
      exact hExtra h s)
    (fun s=>by
      have hF:X₀ (k-1)=X ⟨k-1,by omega⟩:=by funext x;exact dif_pos (by omega)
      rw [hF];exact hFinal s)
  funext i x
  have h:=hz i.val i.isLt x
  change (if h:i.val<k then X ⟨i.val,h⟩ x else 0)=0 at h
  rw [dif_pos i.isLt] at h
  exact h

#print axioms paired_v24_finite_checks1716
end
end RectangularH3.Four.V24
