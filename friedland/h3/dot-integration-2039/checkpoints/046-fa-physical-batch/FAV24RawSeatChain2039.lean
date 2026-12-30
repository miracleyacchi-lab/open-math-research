import FAV24ReverseOwners2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section

/-- Retain the unprojected owner-combination rows and their actual
evaluation marks in every seat. This is the row provenance needed to
consume the true physical matrix, not just ranks of quotient matrices. -/
structure RawSeatState2039 (m b k r : ℕ) {I : Type*} (p : I→ℕ)
    (Q : Matrix (Fin b) (Fin k) ℂ) where
  Y : Matrix (Fin m) (Fin b) ℂ
  raw : ∀i,Matrix (Fin (p i)) (Fin b) ℂ
  mark : ∀i,Fin (p i)→Fin r
  rawRank : Function.Surjective Y.mulVec
  far : Packet.farRank (Y*Q)
  slots : ∀i,Function.Surjective (raw i*Q).mulVec

/-- The true reverse-owner step retains every existing actual row and
appends the actual new W-recipe linear combinations, while rank is
guaranteed by the old active_step and the private-pivot theorem. -/
theorem rawSeatStep2039 {b k r m s d : ℕ} {I : Type*} [Fintype I]
    (p n : I→ℕ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (old : RawSeatState2039 s b k r p Q)
    (rows : ∀i,Fin (n i)→SlotRecipe2039 m (b-s) d)
    (eval : ∀i,Fin (n i)→Fin r)
    (inj : ∀i,Function.Injective (fun j=>(rows i j).pivot))
    (ok : ∀i j j',(rows i j).compatible (rows i j').pivot)
    (cap : ∀i,p i+n i≤k) (mb : m≤b) (ks : k≤s) :
    ∃ X : RawSeatState2039 m b k r (fun i=>p i+n i) Q,∃F,
      Packet.QuotientSplit old.Y F ∧ Packet.Spark (X.Y*F) ∧
      (∀i,X.raw i=(Packet.stackRows (old.raw i)
        (slotMatrix2039 (X.Y*F) (rows i)*X.Y)).submatrix finSumFinEquiv.symm id) ∧
      (∀i,X.mark i=fun t=>Sum.elim (old.mark i) (eval i) (finSumFinEquiv.symm t)) := by
  classical
  obtain ⟨F,Y,quot,sp,hr,hfar,hslots⟩ := ownerActiveRecipes2039
    (fun i=>old.raw i*Q) rows old.slots inj ok cap mb old.Y Q old.rawRank old.far ks
  let N (i : I) := slotMatrix2039 (Y*F) (rows i)*Y
  let R (i : I) := (Packet.stackRows (old.raw i) (N i)).submatrix finSumFinEquiv.symm id
  let E (i : I) (t : Fin (p i+n i)) := Sum.elim (old.mark i) (eval i) (finSumFinEquiv.symm t)
  have rank (i : I) : Function.Surjective (R i*Q).mulVec := by
    have eq : R i*Q =
      (Packet.stackRows (old.raw i*Q) (slotMatrix2039 (Y*F) (rows i)*(Y*Q))).submatrix
        finSumFinEquiv.symm id := by
      ext t j
      unfold R
      simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
      cases h : finSumFinEquiv.symm t with
      | inl u => rfl
      | inr v =>
        have assoc := congrFun (congrFun (Matrix.mul_assoc (slotMatrix2039 (Y*F) (rows i)) Y Q) v) j
        change ((slotMatrix2039 (Y*F) (rows i)*Y)*Q) v j =
          (slotMatrix2039 (Y*F) (rows i)*(Y*Q)) v j
        exact assoc
    rw [eq]
    intro v
    obtain ⟨w,hw⟩ := hslots i (fun t=>v (finSumFinEquiv t))
    refine ⟨w,?_⟩
    ext t
    have hh := congrFun hw (finSumFinEquiv.symm t)
    simpa [Matrix.mulVec] using hh
  exact ⟨⟨Y,R,E,hr,hfar,rank⟩,F,quot,sp,fun _=>rfl,fun _=>rfl⟩

#print axioms rawSeatStep2039
end
end RectangularH3.FA2039S

namespace RectangularH3.FA2039S
noncomputable section
open RectangularH3 Matrix

/-- All final row properties (actual box membership and actual third
seat) can be proved by the same finite chronological path. Every appended
row has a real provenance; none is inferred from rank alone. -/
theorem rawSeat_path_property2039 {t b k r : ℕ} {I : Type*}
    (m : Fin (t+1)→ℕ) (p : Fin (t+1)→I→ℕ)
    (n : Fin t→I→ℕ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (X : ∀i,RawSeatState2039 (m i) b k r (p i) Q)
    (new : ∀i:Fin t,∀j,Matrix (Fin (n i j)) (Fin b) ℂ)
    (ev : ∀i:Fin t,∀j,Fin (n i j)→Fin r)
    (count : ∀i:Fin t,∀j,p i.castSucc j+n i j=p i.succ j)
    (rawNext : ∀i j,(X i.succ).raw j=
        (Packet.stackRows ((X i.castSucc).raw j) (new i j)).submatrix
          (fun u=>finSumFinEquiv.symm (Fin.cast (count i j).symm u)) id)
    (markNext : ∀i j,(X i.succ).mark j=fun u=>
      Sum.elim ((X i.castSucc).mark j) (ev i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm u)))
    (Good : I→(Fin b→ℂ)→Fin r→Prop)
    (init : ∀j u,Good j ((X 0).raw j u) ((X 0).mark j u))
    (newGood : ∀i j u,Good j (new i j u) (ev i j u)) :
    ∀i j u,Good j ((X i).raw j u) ((X i).mark j u) := by
  intro i
  induction i using Fin.induction with
  | zero => exact init
  | succ i ih =>
    intro j u
    rw [rawNext i j,markNext i j]
    change Good j (Packet.stackRows ((X i.castSucc).raw j) (new i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm u)))
      (Sum.elim ((X i.castSucc).mark j) (ev i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm u)))
    cases h : finSumFinEquiv.symm (Fin.cast (count i j).symm u) with
    | inl v => exact ih j v
    | inr v => exact newGood i j v

#print axioms rawSeat_path_property2039
end
end RectangularH3.FA2039S

namespace RectangularH3.FA2039S
noncomputable section
open RectangularH3 Matrix

/-- Actual reverse-owner path retaining raw seat rows, their real marks,
all quotient matrices, Spark and each nontrivial rank dependency. -/
theorem rawSeatChain2039 {t b k r : ℕ} {I : Type*} [Fintype I]
    (m : Fin (t+1)→ℕ) (p : Fin (t+1)→I→ℕ)
    (n : Fin t→I→ℕ) (d : Fin t→ℕ)
    (rows : ∀i:Fin t,∀j,Fin (n i j)→SlotRecipe2039 (m i.succ) (b-m i.castSucc) (d i))
    (eval : ∀i:Fin t,∀j,Fin (n i j)→Fin r)
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (inj : ∀i j,Function.Injective (fun v=>(rows i j v).pivot))
    (ok : ∀i j v v',(rows i j v).compatible (rows i j v').pivot)
    (count : ∀i:Fin t,∀j,p i.castSucc j+n i j=p i.succ j)
    (cap : ∀i:Fin (t+1),∀j,p i j≤k)
    (sizes : ∀i,k≤m i ∧ m i≤b)
    (start : RawSeatState2039 (m 0) b k r (p 0) Q) :
    ∃ X : ∀i,RawSeatState2039 (m i) b k r (p i) Q,
      X 0=start ∧ ∀i:Fin t,∃F,Packet.QuotientSplit (X i.castSucc).Y F ∧
        Packet.Spark ((X i.succ).Y*F) ∧
        (∀j,(X i.succ).raw j=(Packet.stackRows ((X i.castSucc).raw j)
          (slotMatrix2039 ((X i.succ).Y*F) (rows i j)*(X i.succ).Y)).submatrix
          (fun v=>finSumFinEquiv.symm (Fin.cast (count i j).symm v)) id) ∧
        (∀j,(X i.succ).mark j=fun v=>Sum.elim ((X i.castSucc).mark j) (eval i j)
          (finSumFinEquiv.symm (Fin.cast (count i j).symm v))) := by
  classical
  let S (i : Fin (t+1)) := RawSeatState2039 (m i) b k r (p i) Q
  let R (i : Fin t) (old : S i.castSucc) (X : S i.succ) : Prop :=
    ∃F,Packet.QuotientSplit old.Y F ∧ Packet.Spark (X.Y*F) ∧
      (∀j,X.raw j=(Packet.stackRows (old.raw j)
        (slotMatrix2039 (X.Y*F) (rows i j)*X.Y)).submatrix
        (fun v=>finSumFinEquiv.symm (Fin.cast (count i j).symm v)) id) ∧
      (∀j,X.mark j=fun v=>Sum.elim (old.mark j) (eval i j)
        (finSumFinEquiv.symm (Fin.cast (count i j).symm v)))
  have step (i : Fin t) (old : S i.castSucc) : ∃X,R i old X := by
    obtain ⟨X,F,quot,sp,hraw,hev⟩ := rawSeatStep2039 (p i.castSucc) (n i) Q old
      (rows i) (eval i) (inj i) (ok i) (fun j=>by rw [count];exact cap _ _)
      (sizes i.succ).2 (sizes i.castSucc).1
    let newRaw (j : I) := (X.raw j).submatrix (Fin.cast (count i j).symm) id
    let newEval (j : I) (v : Fin (p i.succ j)) := X.mark j (Fin.cast (count i j).symm v)
    have rank (j : I) : Function.Surjective (newRaw j*Q).mulVec := by
      intro f
      obtain ⟨w,hw⟩ := X.slots j (fun t=>f (Fin.cast (count i j) t))
      refine ⟨w,?_⟩
      ext z
      have h := congrFun hw (Fin.cast (count i j).symm z)
      simpa [newRaw,Matrix.mulVec,Matrix.mul_apply] using h
    let X' : S i.succ := ⟨X.Y,newRaw,newEval,X.rawRank,X.far,rank⟩
    refine ⟨X',F,quot,sp,?_,?_⟩
    · intro j
      ext v z
      change X.raw j (Fin.cast (count i j).symm v) z=_
      rw [hraw]
      rfl
    · intro j
      funext v
      change X.mark j (Fin.cast (count i j).symm v)=_
      rw [hev]
  exact finitePath2039 (t:=t) (S:=S) R start step

#print axioms rawSeatChain2039
end
end RectangularH3.FA2039S
