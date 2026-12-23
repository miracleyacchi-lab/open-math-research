import FourPairedShortBudget1716
import FourPairedMarkedFrame1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix Classical
noncomputable section

/-- Actual shortened mark roster and pure-pair frame on the physical
B0 coordinates. All D marks, predecessors and moments use one exact
reindexing of the true exponent positions; t may now be the actual
paired interpolation roster. -/
theorem paired_native_marks1716 {b D δ q:ℕ} (hD:0<D) (hδ:δ≤D)
    (hq:0<q) (hDB:D≤b) (W:Fin (D+2)→ℕ)
    (hTotal:(∑j,W j)≤b) (hW:∀j,W j=q+1∨W j=q+2)
    (t:Fin (b+D-δ)→ℂ) (ht:Function.Injective t) (ht0:∀i,t i≠0):
    ∃ (ρ:Equiv.Perm (Fin D)) (e:ℕ),
      let N:=fun j=>W (markedIdx1405 (ρ j))
      let V:=fun j=>N j-1
      (∀h:Fin 2,W (ordinaryIdx1405 h)≤e) ∧
      (∀j,N j≤N ⟨0,hD⟩) ∧
      (∀j,N j=N ⟨0,hD⟩∨N j+1=N ⟨0,hD⟩) ∧
      ∃ (E:Fin (b-δ)≃PaperRows1405 e D V)
        (row:Fin (b-δ)↪Fin (b+D-δ)) (mark:Fin D↪Fin (b+D-δ))
        (pre:Fin D↪Fin (b-δ)) (Y:Matrix (Fin (b-δ)) (Fin (b+D-δ)) ℂ)
        (w:Fin D→Fin (b+D-δ)→ℂ),
      (∀x,(row x).val=paperRowNat1405 V (E x)) ∧
      (∀j,(mark j).val=paperMarkNat1405 e V j) ∧
      (∀x j,row x≠mark j) ∧ (∀j,(row (pre j)).val+1=(mark j).val) ∧
      Function.Surjective Y.mulVec ∧ (∀ j,Y.mulVec (w j)=0) ∧ (∀j i,w j i≠0) ∧
      (∀ j i x u,u-1≤(mark j).val →
        markedMoment1405 t Y w u j i x =
          if (row x).val≤(mark j).val ∧ (mark j).val-(row x).val<u
          then t i^(u-1-((mark j).val-(row x).val)) else 0) := by
  classical
  obtain ⟨ρ,e,hB,hOrd,hMax,hPos,hShape⟩:=paired_short_mark_budget1716 hD hδ hq hDB W hTotal hW
  let N:=fun j=>W (markedIdx1405 (ρ j))
  let V:=fun j=>N j-1
  change e+(∑j,V j)=b-δ at hB
  have hM:e+(∑j,V j)+D=b+D-δ:=by omega
  obtain ⟨row0,mark,pre0,hRow,hMark,hDis,hPre⟩:=paired_predecessor_roster1716 V hPos hM
  have hCard:Fintype.card (Fin (b-δ))=Fintype.card (PaperRows1405 e D V):=by
    simpa only [PaperRows1405,Fintype.card_fin,Fintype.card_sum,Fintype.card_sigma] using hB.symm
  let E:Fin (b-δ)≃PaperRows1405 e D V:=Fintype.equivOfCardEq hCard
  let row:=E.toEmbedding.trans row0
  let pre:=pre0.trans E.symm.toEmbedding
  have hDis':∀x j,row x≠mark j:=fun x j=>hDis (E x) j
  have hPre':∀j,(row (pre j)).val+1=(mark j).val:=by
    intro j
    change (row0 (E (E.symm (pre0 j)))).val+1=(mark j).val
    rw [E.apply_symm_apply]
    exact hPre j
  obtain ⟨Y,w,hY,_,hw,hn,hMoment⟩:=paired_marked_frame1520 row mark hDis' t ht ht0
  exact ⟨ρ,e,hOrd,hMax,hShape,E,row,mark,pre,Y,w,fun x=>hRow (E x),hMark,hDis',hPre',hY,hw,hn,hMoment⟩

#print axioms paired_native_marks1716
end
end RectangularH3.Four.V24
