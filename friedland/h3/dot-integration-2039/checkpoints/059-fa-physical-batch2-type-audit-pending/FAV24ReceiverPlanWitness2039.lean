import FAV24RawSeatChain2039
import FAV24SeatLifts2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section

/-- The actual marks for the fixed own and predecessor owners in one
receiver. The two matrices use this identical raw label embedding. -/
def fixedReceiverMarks2039 {r ng t : ℕ} (m : Fin (t+1)→ℕ)
    (labels : (Fin ng ⊕ (Σi:Fin (t+1),Fin (m i)))≃Fin r) :
    Fin (ng+m 0)↪Fin r where
  toFun j := Sum.elim (fun x=>labels (.inl x))
    (fun x=>labels (.inr ⟨0,x⟩)) (finSumFinEquiv.symm j)
  inj' := by
    intro i j h
    apply finSumFinEquiv.symm.injective
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j
    all_goals simp only [hi,hj,Sum.elim_inl,Sum.elim_inr] at h
    all_goals try exact False.elim (by simpa using labels.injective h)
    · exact congrArg Sum.inl (Sum.inl_injective (labels.injective h))
    · have he := Sum.inr_injective (labels.injective h)
      exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

def ownerRowsAt2039 {r ng t b : ℕ} (m : Fin (t+1)→ℕ)
    (labels : (Fin ng ⊕ (Σi:Fin (t+1),Fin (m i)))≃Fin r)
    (Y : Fin r→Fin b→ℂ) (i : Fin (t+1)) : Matrix (Fin (m i)) (Fin b) ℂ :=
  fun j=>Y (labels (.inr ⟨i,j⟩))

def ownRowsAt2039 {r ng t b : ℕ} (m : Fin (t+1)→ℕ)
    (labels : (Fin ng ⊕ (Σi:Fin (t+1),Fin (m i)))≃Fin r)
    (Y : Fin r→Fin b→ℂ) : Matrix (Fin ng) (Fin b) ℂ :=
  fun j=>Y (labels (.inl j))

/-- Actual one-receiver raw specialization from its exact finite marked
seat plan. Y and Z are single matrices on the original r marks; the
reverse path's Y rows and the fixed quotient's Z rows agree literally
with these same labels. Every planned row is in its actual seat, unused
outside marks are allowed, and no geometric rank supply is assumed. -/
theorem receiver_plan_witness2039 {r b c ng t : ℕ} {I : Type*}
    (m : Fin (t+1)→ℕ)
    (labels : (Fin ng ⊕ (Σi:Fin (t+1),Fin (m i)))≃Fin r)
    (placed : I↪Fin r)
    (k : ℕ) (hk : k=b-ng) (ell : ℕ) (hell : ell=c-(ng+m 0))
    (fixedBound : ng+m 0≤c) (ngb : ng≤b)
    (outside : ∀v j,placed v≠fixedReceiverMarks2039 m labels j)
    (seat : I→Fin ell)
    (p : Fin (t+1)→Fin ell→ℕ) (n : Fin t→Fin ell→ℕ) (d : Fin t→ℕ)
    (rows : ∀i:Fin t,∀j,Fin (n i j)→SlotRecipe2039 (m i.succ) (b-m i.castSucc) (d i))
    (eval : ∀i:Fin t,∀j,Fin (n i j)→Fin r)
    (evalSeat : ∀i j u,∃v,placed v=eval i j u ∧ seat v=j)
    (inj : ∀i j,Function.Injective (fun v=>(rows i j v).pivot))
    (ok : ∀i j v v',(rows i j v).compatible (rows i j v').pivot)
    (count : ∀i:Fin t,∀j,p i.castSucc j+n i j=p i.succ j)
    (init : ∀j,p 0 j=0)
    (cap : ∀i:Fin (t+1),∀j,p i j≤k)
    (sizes : ∀i,k≤m i ∧ m i≤b) :
    ∃ Y : Fin r→Fin b→ℂ,∃ Z : Fin r→Fin c→ℂ,
      ∃ P : Matrix (Fin b) (Fin k) ℂ,∃ Q : Matrix (Fin c) (Fin ell) ℂ,
      ∃ X : ∀i,RawSeatState2039 (m i) b k r (p i) P,
      ∃ F : ∀i:Fin t,Matrix (Fin b) (Fin (b-m i.castSucc)) ℂ,
      Packet.QuotientSplit (ownRowsAt2039 m labels Y) (P.submatrix id (Fin.cast hk.symm)) ∧
      Packet.QuotientSplit (fun i=>Z (fixedReceiverMarks2039 m labels i))
        (Q.submatrix id (Fin.cast hell.symm)) ∧
      (∀i,(X i).Y=ownerRowsAt2039 m labels Y i) ∧
      (∀i,Packet.QuotientSplit (X i.castSucc).Y (F i) ∧ Packet.Spark ((X i.succ).Y*F i)) ∧
      (∀i j,(X i.succ).raw j=(Packet.stackRows ((X i.castSucc).raw j)
        (slotMatrix2039 ((X i.succ).Y*F i) (rows i j)*(X i.succ).Y)).submatrix
          (fun v=>finSumFinEquiv.symm (Fin.cast (count i j).symm v)) id) ∧
      (∀i j,(X i.succ).mark j=fun v=>Sum.elim ((X i.castSucc).mark j) (eval i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm v))) ∧
      (∀i j u,Matrix.vecMul (Z (eval i j u)) Q=(1:Matrix (Fin ell) (Fin ell) ℂ) j) := by
  classical
  subst k
  subst ell
  obtain ⟨U,P,V,hU,hP,hV,hSpark,hFar⟩ := receiver_start2039 ngb (sizes 0).2
  let start : RawSeatState2039 (m 0) b (b-ng) r (p 0) P :=
    ⟨V,fun _=>0,(fun j u=>Fin.elim0 (Fin.cast (init j) u)),hV,hFar,by
      intro j f
      refine ⟨0,?_⟩
      ext u
      exact Fin.elim0 (Fin.cast (init j) u)⟩
  obtain ⟨X,h0,hPath⟩ := rawSeatChain2039 m p n d rows eval P inj ok count cap sizes start
  choose F hF hS hRaw hMark using hPath
  let Y : Fin r→Fin b→ℂ := fun t=>Sum.elim U (fun x=>(X x.1).Y x.2) (labels.symm t)
  have own : ownRowsAt2039 m labels Y=U := by
    ext i j
    simp only [ownRowsAt2039,Y,Equiv.symm_apply_apply]
    rfl
  have seq (i : Fin (t+1)) : (X i).Y=ownerRowsAt2039 m labels Y i := by
    ext u j
    simp only [ownerRowsAt2039,Y,Equiv.symm_apply_apply]
    rfl
  obtain ⟨Q,Z,hfixed,hQ,hseat⟩ := actual_seat_quotient2039 fixedBound
    (fixedReceiverMarks2039 m labels) placed outside seat
  have hEval (i : Fin t) (j : Fin (c-(ng+m 0))) (u : Fin (n i j)) :
      Matrix.vecMul (Z (eval i j u)) Q=(1:Matrix (Fin (c-(ng+m 0))) (Fin (c-(ng+m 0))) ℂ) j := by
    obtain ⟨v,he,hs⟩:=evalSeat i j u
    have hh := hseat v
    rw [he,hs] at hh
    exact hh
  refine ⟨Y,Z,P,Q,X,F,?_,?_,seq,fun i=>⟨hF i,hS i⟩,hRaw,hMark,hEval⟩
  · simpa [own] using hP
  · simpa using hQ

#print axioms receiver_plan_witness2039
end
end RectangularH3.FA2039S
