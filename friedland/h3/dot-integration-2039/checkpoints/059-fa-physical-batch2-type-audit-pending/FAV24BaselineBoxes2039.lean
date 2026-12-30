import FAV24PhysicalPolynomial2039
import FAV24ReceiverRank2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P] [DecidableEq Q]

theorem physical_col_mem2039 (T : Matrix (TensorIndex a b c)
    (PhysicalColumns2039 a b c r Q P) ℂ)
    (j : PhysicalColumns2039 a b c r Q P) :
    (fun i=>T i j)∈T.mulVecLin.range := by
  classical
  refine ⟨Pi.single j 1,?_⟩
  ext i
  simp [Matrix.mulVec]

/-- Actual physical zero-chart C-arm columns supply the first quotient
kernel in each receiver. -/
theorem physicalOwnY2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q)
    (t : Fin r) (w : Fin c→ℂ) :
    Packet.box (Packet.axis (owner t)) (Y t) w ∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have hsum : Packet.box (Packet.axis (owner t)) (Y t) w =
      ∑ k:Fin c,w k • (fun i=>T i (.inl (.inl (t,.inr (.inr k))))) := by
    ext i
    rcases i with ⟨i,j,k⟩
    simp only [Packet.box,Packet.axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (if owner t=i then 1 else 0)*(Y t j*w k)=
      ∑x,w x*(if x=k then (if i=owner t then 1 else 0)*Y t j else 0)
    by_cases h:i=owner t
    · simp [h,mul_comm]
    · simp [h,Ne.symm h]
  rw [hsum]
  exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (physical_col_mem2039 T _))

/-- Actual physical zero-chart B-arm columns supply the own third-factor
rows, at the same physical owner and mark. -/
theorem physicalOwnZ2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q)
    (t : Fin r) (v : Fin b→ℂ) :
    Packet.box (Packet.axis (owner t)) v (Z t) ∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have hsum : Packet.box (Packet.axis (owner t)) v (Z t) =
      ∑ j:Fin b,v j • (fun i=>T i (.inl (.inl (t,.inr (.inl j))))) := by
    ext i
    rcases i with ⟨i,j,k⟩
    simp only [Packet.box,Packet.axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (if owner t=i then 1 else 0)*(v j*Z t k)=
      ∑x,v x*(if x=j then (if i=owner t then 1 else 0)*Z t k else 0)
    by_cases h:i=owner t
    · simp [h]
    · simp [h,Ne.symm h]
  rw [hsum]
  exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (physical_col_mem2039 T _))

/-- Actual ordinary exterior first-factor arm, no independent projection. -/
theorem physicalOrdinary2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q)
    (t : Fin r) (g : Fin a) :
    Packet.box (Packet.axis g) (Y t) (Z t)∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have eq : Packet.box (Packet.axis g) (Y t) (Z t) =
      fun i=>T i (.inl (.inl (t,.inl g))) := by
    ext i
    rcases i with ⟨i,j,k⟩
    change (if g=i then 1 else 0)*(Y t j*Z t k)=
      (if g=i then Y t j*Z t k else 0)
    split <;> simp
  rw [eq]
  exact physical_col_mem2039 T _

/-- The actual D0 column is the crossed predecessor-owner product on
its real successor receiver. -/
theorem physicalNextBox2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) (q : Q) :
    Packet.box (Packet.axis (next (owner (l q)))) (Y (l q)) (Z (u q))∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have eq : Packet.box (Packet.axis (next (owner (l q)))) (Y (l q)) (Z (u q)) =
      fun i=>T i (.inl (.inr q)) := by
    ext i
    rcases i with ⟨i,j,k⟩
    change (if next (owner (l q))=i then 1 else 0)*(Y (l q) j*Z (u q) k)=
      (if i=next (owner (l q)) then Y (l q) j*Z (u q) k else 0)
    by_cases h:i=next (owner (l q))
    · simp [h]
    · simp [h,Ne.symm h]
  rw [eq]
  exact physical_col_mem2039 T _

#print axioms physicalOwnY2039
#print axioms physicalOwnZ2039
#print axioms physicalOrdinary2039
#print axioms physicalNextBox2039
end
end RectangularH3.FA2039S
