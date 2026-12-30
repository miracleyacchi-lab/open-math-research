import FAV24SlotRecipes2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section

/-- A state retains the actual last processed owner's rows, all current
seat matrices, and the exact rank conditions needed by its predecessor. -/
structure ReverseOwnerState2039 (m b k : ℕ) {ι : Type*} (p : ι→ℕ)
    (Q : Matrix (Fin b) (Fin k) ℂ) where
  Y : Matrix (Fin m) (Fin b) ℂ
  B : ∀i,Matrix (Fin (p i)) (Fin k) ℂ
  rawRank : Function.Surjective Y.mulVec
  far : Packet.farRank (Y*Q)
  slots : ∀i,Function.Surjective (B i).mulVec

/-- A finite path of genuine dependent states. All transitions are taken
with previous states fixed, so this cannot infer joint rank from
unrelated marginal existential choices. -/
theorem finitePath2039 {t : ℕ} {S : Fin (t+1)→Type*}
    (R : ∀i:Fin t,S i.castSucc→S i.succ→Prop)
    (x0 : S 0) (step : ∀i x,∃y,R i x y) :
    ∃ x : ∀i,S i,x 0=x0 ∧ ∀i,R i (x i.castSucc) (x i.succ) := by
  classical
  let x : ∀i,S i := fun i=>Fin.induction x0
    (fun i x=>Classical.choose (step i x)) i
  refine ⟨x,by simp [x],?_⟩
  intro i
  have h := Classical.choose_spec (step i (x i.castSucc))
  simpa [x] using h

/-- Reverse exact owner induction, consuming the original active_step and
all the private-pivot recipe conditions. The previous owner matrix in each
QuotientSplit is the actual preceding state of this one sequence. -/
theorem reverseOwnerRecipes2039 {t b k : ℕ} {ι : Type*} [Fintype ι]
    (m : Fin (t+1)→ℕ) (p : Fin (t+1)→ι→ℕ)
    (n : Fin t→ι→ℕ) (d : Fin t→ℕ)
    (rows : ∀i:Fin t,∀j,Fin (n i j)→SlotRecipe2039 (m i.succ) (b-m i.castSucc) (d i))
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (inj : ∀i j,Function.Injective (fun v=>(rows i j v).pivot))
    (ok : ∀i j v v',(rows i j v).compatible (rows i j v').pivot)
    (count : ∀i:Fin t,∀j,p i.castSucc j+n i j=p i.succ j)
    (cap : ∀i:Fin (t+1),∀j,p i j≤k)
    (sizes : ∀i,k≤m i ∧ m i≤b)
    (start : ReverseOwnerState2039 (m 0) b k (p 0) Q) :
    ∃ X : ∀i,ReverseOwnerState2039 (m i) b k (p i) Q,
      X 0=start ∧ ∀ i:Fin t,∃F,
      Packet.QuotientSplit (X i.castSucc).Y F ∧
      Packet.Spark ((X i.succ).Y*F) ∧
      ∀j,(X i.succ).B j=
        (Packet.stackRows ((X i.castSucc).B j)
          (slotMatrix2039 ((X i.succ).Y*F) (rows i j)*((X i.succ).Y*Q))).submatrix
            (fun t=>finSumFinEquiv.symm (Fin.cast (count i j).symm t)) id := by
  classical
  let R (i : Fin t) (X : ReverseOwnerState2039 (m i.castSucc) b k (p i.castSucc) Q)
      (Y : ReverseOwnerState2039 (m i.succ) b k (p i.succ) Q) : Prop :=
    ∃F,Packet.QuotientSplit X.Y F ∧ Packet.Spark (Y.Y*F) ∧
      ∀ j,Y.B j=(Packet.stackRows (X.B j)
        (slotMatrix2039 (Y.Y*F) (rows i j)*(Y.Y*Q))).submatrix
          (fun t=>finSumFinEquiv.symm (Fin.cast (count i j).symm t)) id
  have step (i : Fin t) (X : ReverseOwnerState2039 (m i.castSucc) b k (p i.castSucc) Q) :
      ∃Y,R i X Y := by
    obtain ⟨F,Y,hF,hS,hr,hfar,hslots⟩ := ownerActiveRecipes2039 X.B (rows i)
      X.slots (inj i) (ok i) (fun j=>by rw [count];exact cap _ _)
      (sizes i.succ).2 X.Y Q X.rawRank X.far (sizes i.castSucc).1
    let C (j : ι) := Packet.stackRows (X.B j)
      (slotMatrix2039 (Y*F) (rows i j)*(Y*Q))
    let C' (j : ι) := (C j).submatrix (fun t=>finSumFinEquiv.symm (Fin.cast (count i j).symm t)) id
    have hs (j : ι) : Function.Surjective (C' j).mulVec := by
      intro v
      obtain ⟨w,hw⟩ := hslots j (fun t=>v (Fin.cast (count i j) (finSumFinEquiv t)))
      refine ⟨w,?_⟩
      ext z
      have h := congrFun hw (finSumFinEquiv.symm (Fin.cast (count i j).symm z))
      simpa [C',C,Matrix.mulVec] using h
    exact ⟨⟨Y,C',hr,hfar,hs⟩,F,hF,hS,fun _=>rfl⟩
  exact finitePath2039 (t:=t) (S:=fun i=>ReverseOwnerState2039 (m i) b k (p i) Q) R start step

#print axioms finitePath2039
#print axioms reverseOwnerRecipes2039
end
end RectangularH3.FA2039S
