import FourActualOneSideBySchedule1520
import FourPhysicalGrid1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Both general ordinary V24 budgets, on exactly the same original
labels. First choose each monomial degree, then intersect the two
nonempty actual raw rank opens and the one global distinct-slope open. -/
theorem ordinary_two_side_by_schedules1520 {b c m n D Q k l k' l':ℕ}
    (hD:0<D) (hQ:0<Q) (hk:D+2≤k) (hk':Q+2≤k')
    (hkb:k<b) (hk'b:k'<b) (hb:k+D-1≤b) (hb':k'+Q-1≤b)
    (hm:m=b+D) (hn:n=b+Q) (hnk:n=2*b-k) (hmk:m=2*b-k')
    (hc:c=n+l) (hc':c=m+l')
    (hS:∃ (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
      (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ),
      ((∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (ordinaryIdx1405 0) ∧ 2≤W (ordinaryIdx1405 1))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0)
    (hS':∃ (W:Fin (Q+2)→ℕ) (col:∀j:Fin (Q+2),Fin (W j)→Fin k')
      (t:Fin n→ℂ) (ζ:Fin n→Fin l'→ℂ),
      ((∑j,W j)=k' ∨ ((∑j,W j)≤k'+Q+1 ∧ 2≤W (ordinaryIdx1405 0) ∧ 2≤W (ordinaryIdx1405 1))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k'→Fin l'→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0) :
    GridSpan 4 b c (m+n) := by
  let J:=firstGroup1442 m n
  let H:=secondGroup1442 m n
  have hDis (i:Fin m) (j:Fin n):J i≠H j := by
    intro h
    have hv:=congrArg Fin.val h
    change i.val=m+j.val at hv
    have:=i.isLt
    omega
  obtain ⟨u,g⟩:=actual_one_side_by_schedule1520 J H hDis hD hk hkb hb hm hnk hc hS
  obtain ⟨u',g'⟩:=actual_one_side_by_schedule1520 H J (fun j i=>Ne.symm (hDis i j))
    hQ hk' hk'b hb' hn hmk hc' hS'
  obtain ⟨p,⟨w,hw,hRank⟩,⟨v,hv,hRank'⟩,ht⟩:=(g.and (g'.and (side_raw_distinct1442 (r:=m+n) (b:=b) (c:=c)))).nonempty
  apply physical_both_sides_grid1442 (sideRawSlope1442 p) (sideRawY1442 p) (sideRawZ1442 p) w v u u' ht
  · intro j h
    have hh:=congrFun (hw j) h
    simpa [sideSourceY1442,Matrix.mulVec,dotProduct,mul_comm,J] using hh
  · intro j h
    have hh:=congrFun (hv j) h
    simpa [sideSourceY1442,Matrix.mulVec,dotProduct,mul_comm,H] using hh
  · exact hRank
  · exact hRank'

#print axioms ordinary_two_side_by_schedules1520
end
end RectangularH3.Four.V24
