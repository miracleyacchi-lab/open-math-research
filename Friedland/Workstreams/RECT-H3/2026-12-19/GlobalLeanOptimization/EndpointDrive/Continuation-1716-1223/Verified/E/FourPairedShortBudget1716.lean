import FourMarkBudget1405
import FourMarkRoster1405
namespace RectangularH3.Four.V24
open scoped BigOperators
noncomputable section

/-- V24 §6.21: shorten each marked block by one actual row, keeping the
two full ordinary intervals. The δ missing source rows are paid by at
least δ of the D ordinary mark shortenings, not by reusing an old row.
The maximum marked width is placed at the first mark. -/
theorem paired_short_mark_budget1716 {b D δ q:ℕ} (hD:0<D) (hδ:δ≤D)
    (hq:0<q) (hDB:D≤b) (W:Fin (D+2)→ℕ)
    (hTotal:(∑j,W j)≤b) (hW:∀j,W j=q+1∨W j=q+2) :
    ∃ (ρ:Equiv.Perm (Fin D)) (e:ℕ),
      let N:=fun j=>W (markedIdx1405 (ρ j))
      let V:=fun j=>N j-1
      e+(∑j,V j)=b-δ ∧
      (∀h:Fin 2,W (ordinaryIdx1405 h)≤e) ∧
      (∀j,N j≤N ⟨0,hD⟩) ∧ (∀j,0<V j) ∧
      (∀j,N j=N ⟨0,hD⟩∨N j+1=N ⟨0,hD⟩) := by
  classical
  let N0:Fin D→ℕ:=fun j=>W (markedIdx1405 j)
  obtain ⟨j,_,hm⟩:=Finset.exists_max_image Finset.univ N0 ⟨⟨0,hD⟩,Finset.mem_univ _⟩
  let ρ:Equiv.Perm (Fin D):=Equiv.swap ⟨0,hD⟩ j
  let N:Fin D→ℕ:=fun i=>N0 (ρ i)
  let V:Fin D→ℕ:=fun i=>N i-1
  have hNV(i:Fin D):V i+1=N i:=by
    have h:=hW (markedIdx1405 (ρ i))
    change N i=q+1∨N i=q+2 at h
    change N i-1+1=N i
    omega
  have hPos(i:Fin D):0<V i:=by
    have h:=hW (markedIdx1405 (ρ i))
    change N i=q+1∨N i=q+2 at h
    change 0<N i-1
    omega
  have hsum:(∑j,N j)=∑j,N0 j:=Equiv.sum_comp ρ N0
  have hVsum:(∑j,V j)+D=∑j,N j:=by
    calc
      _=(∑j:Fin D,(V j+1)):=by simp [Finset.sum_add_distrib]
      _=_:=Finset.sum_congr rfl (fun i _=>hNV i)
  have ht:=ordinary_marked_sum1405 W
  change (∑j,W j)=W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)+(∑j,N0 j) at ht
  rw [←hsum,←hVsum] at ht
  let e:=b-δ-(∑j,V j)
  have hfit:(∑j,V j)≤b-δ ∧ W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)≤e:=by
    unfold e
    omega
  have hmax(i:Fin D):N i≤N ⟨0,hD⟩:=by
    change N0 (ρ i)≤N0 (ρ ⟨0,hD⟩)
    rw [show ρ ⟨0,hD⟩=j by exact Equiv.swap_apply_left _ _]
    exact hm _ (Finset.mem_univ _)
  refine ⟨ρ,e,Nat.sub_add_cancel hfit.1,?_,hmax,hPos,?_⟩
  · intro i
    fin_cases i
    · change W (ordinaryIdx1405 0)≤e
      omega
    · change W (ordinaryIdx1405 1)≤e
      omega
  · intro i
    have hi:=hW (markedIdx1405 (ρ i))
    have h0:=hW (markedIdx1405 (ρ ⟨0,hD⟩))
    change N i=q+1∨N i=q+2 at hi
    change N ⟨0,hD⟩=q+1∨N ⟨0,hD⟩=q+2 at h0
    have :=hmax i
    change N i=N ⟨0,hD⟩∨N i+1=N ⟨0,hD⟩
    omega

/-- Each shortened block still has its original preceding row, with
an independent label and exact exponent one before its mark. -/
theorem paired_predecessor_roster1716 {e D M:ℕ} (V:Fin D→ℕ) (hV:∀j,0<V j)
    (hm:e+(∑i,V i)+D=M) :
    ∃ (row:PaperRows1405 e D V↪Fin M) (mark:Fin D↪Fin M)
      (pre:Fin D↪PaperRows1405 e D V),
      (∀x,(row x).val=paperRowNat1405 V x) ∧
      (∀j,(mark j).val=paperMarkNat1405 e V j) ∧
      (∀x j,row x≠mark j) ∧ (∀j,(row (pre j)).val+1=(mark j).val) := by
  obtain ⟨row,mark,hRow,hMark,hDis⟩:=paper_mark_roster1405 V hm
  let pre:Fin D↪PaperRows1405 e D V:=⟨fun j=>Sum.inr ⟨j,⟨V j-1,by have:=hV j;omega⟩⟩,
    fun j k h=>congrArg Sigma.fst (Sum.inr.inj h)⟩
  refine ⟨row,mark,pre,hRow,hMark,hDis,?_⟩
  intro j
  rw [hRow,hMark]
  change paperOffset1405 e V j+(V j-1)+1=paperMarkNat1405 e V j
  unfold paperMarkNat1405
  have:=hV j
  omega

#print axioms paired_short_mark_budget1716
#print axioms paired_predecessor_roster1716
end
end RectangularH3.Four.V24
