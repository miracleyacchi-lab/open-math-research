import ResearchVerification.Friedland.SquareH2.GroupBasisPivot
import ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot
import ResearchVerification.Friedland.SquareH2.GroupZPivot
import ResearchVerification.Friedland.SquareH2.GroupParameterBudget

/-! Compose the three actual pivot stages of the sharp coupled-group
incidence proof. All choices of labels and pivots are discrete;
only the original tensor parameters and the genuine free
coordinates are polynomial variables. This module constructs the
full chart for a selected layout and proves recovery. Selection
of the layout and its exact count are separate interfaces. -/

namespace ResearchVerification.Friedland.SquareH2.GroupChartComposition

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J L : Type} {h q N p : ℕ}

abbrev Others (e : Fin h ↪ L) := KernelPivotChart.Outside e

structure Layout (L : Type) (h q : ℕ) where
  basis : Fin h ↪ L
  failedBasis : Fin q ↪ Fin h
  failed : Finset L

noncomputable def coeffCount (l : Layout L h q) (i : Others l.basis) : ℕ := by
  classical
  exact if i.val ∈ l.failed then q else h

abbrev Coeff (l : Layout L h q) (i : Others l.basis) :=
  Fin (coeffCount l i)

noncomputable def basisAt (l : Layout L h q) (i : Others l.basis)
    (k : Coeff l i) : Fin h := by
  classical
  by_cases hi : i.val ∈ l.failed
  · exact l.failedBasis (Fin.cast (by simp [coeffCount,hi]) k)
  · exact Fin.cast (by simp [coeffCount,hi]) k

abbrev R0 (I : Type) (q p : ℕ) := Fin (q*p) ↪ Fin q × I
abbrev C0 (J : Type) (h q p : ℕ) := Fin (q*p) ↪ Fin h × J

abbrev P0 (P : Type) (c : C0 J h q p) :=
  KernelPivotChart.Param (GroupBasisPivot.OldParam P q h) c

def firstLift (c : C0 J h q p) (x : P) : P0 P c := .inl (.inl x)

noncomputable def firstA (A : I → J → MvPolynomial P ℂ)
    (c : C0 J h q p) (i : I) (j : J) : MvPolynomial (P0 P c) ℂ :=
  rename (firstLift c) (A i j)

noncomputable def firstDen (A B : I → J → MvPolynomial P ℂ)
    (l : Layout L h q) (r : R0 I q p) (c : C0 J h q p) :
    MvPolynomial (P0 P c) ℂ :=
  KernelPivotChart.den (GroupBasisPivot.blockPoly A B l.failedBasis) r c

noncomputable def firstNum [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (k : Fin h) (j : J) :
    MvPolynomial (P0 P c) ℂ :=
  KernelPivotChart.numerator (GroupBasisPivot.blockPoly A B l.failedBasis) r c (k,j)

abbrev R1 (I : Type) (l : Layout L h q) (N : ℕ) :=
  GroupNonbasisPivot.RowPivot (Others l.basis) I N
abbrev C1 (J : Type) (l : Layout L h q) (N : ℕ) :=
  GroupNonbasisPivot.ColPivot (Others l.basis) J N

abbrev P1 (P : Type) (l : Layout L h q) (c : C0 J h q p) (e : C1 J l N) :=
  GroupNonbasisPivot.Params (P0 P c) (Coeff l) e

noncomputable def secondA (A : I → J → MvPolynomial P ℂ)
    (l : Layout L h q) (c : C0 J h q p) (e : C1 J l N)
    (i : I) (j : J) : MvPolynomial (P1 P l c e) ℂ :=
  rename (GroupNonbasisPivot.liftOld (K:=Coeff l) e) (firstA A c i j)

noncomputable def secondDen [Fintype L]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (s : R1 I l N) (e : C1 J l N) :
    MvPolynomial (P1 P l c e) ℂ := by
  classical
  exact GroupNonbasisPivot.newDen (K:=Coeff l) (firstA A c) (firstDen A B l r c) s e

noncomputable def secondNum [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (r : R0 I q p) (c : C0 J h q p) (s : R1 I l N) (e : C1 J l N)
    (i : L) (j : J) : MvPolynomial (P1 P l c e) ℂ := by
  classical
  exact if hi : i ∈ Set.range l.basis then
    GroupNonbasisPivot.basisNum (K:=Coeff l) (firstA A c)
      (firstDen A B l r c) (firstNum A B l r c) s e (Classical.choose hi) j
  else GroupNonbasisPivot.otherNum (firstA A c) (firstDen A B l r c)
    (firstNum A B l r c) (basisAt l) s e ⟨i,hi⟩ j

abbrev R2 (l : Layout L h q) := GroupZPivot.RowPivot (h:=h) l.failed
abbrev C2 (I : Type) (l : Layout L h q) := GroupZPivot.ColPivot (h:=h) I l.failed

abbrev P2 (P : Type) (l : Layout L h q) (c : C0 J h q p)
    (e : C1 J l N) (v : C2 I l) :=
  GroupZPivot.Params (P1 P l c e) l.failed v

/-- All three pivot choices are finite data, not real or complex
parameters. -/
abbrev PivotData (I J : Type) (l : Layout L h q) (p N : ℕ) :=
  (R0 I q p × C0 J h q p) × ((R1 I l N × C1 J l N) × (R2 l × C2 I l))

abbrev Params (P : Type) (l : Layout L h q) (w : PivotData I J l p N) :=
  P2 P l w.1.2 w.2.1.2 w.2.2.2

def oldLift (l : Layout L h q) (w : PivotData I J l p N) (a : P) :
    Params P l w :=
  .inl (GroupNonbasisPivot.liftOld (K:=Coeff l) w.2.1.2 (firstLift w.1.2 a))

noncomputable def finalDen [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (w : PivotData I J l p N) : MvPolynomial (Params P l w) ℂ :=
  GroupZPivot.den (secondA A l w.1.2 w.2.1.2)
    (secondA B l w.1.2 w.2.1.2)
    (secondDen A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
    (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
    l.basis l.failed w.2.2.1 w.2.2.2

noncomputable def finalNum [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (w : PivotData I J l p N) (a : L × (J ⊕ I)) :
    MvPolynomial (Params P l w) ℂ :=
  a.2.elim
    (fun j => GroupZPivot.yNum (secondA A l w.1.2 w.2.1.2)
      (secondA B l w.1.2 w.2.1.2)
      (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      l.basis l.failed w.2.2.1 w.2.2.2 a.1 j)
    (fun i => GroupZPivot.zNum (secondA A l w.1.2 w.2.1.2)
      (secondA B l w.1.2 w.2.1.2)
      (secondDen A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      (secondNum A B l w.1.1 w.1.2 w.2.1.1 w.2.1.2)
      l.basis l.failed w.2.2.1 w.2.2.2 a.1 i)

def actual (y : L → J → ℂ) (z : L → I → ℂ)
    (a : L × (J ⊕ I)) : ℂ := a.2.elim (y a.1) (z a.1)

noncomputable def firstPack (l : Layout L h q) (c : C0 J h q p)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (y : L → J → ℂ) : P0 P c → ℂ :=
  KernelPivotChart.pack c (Sum.elim x a) (fun v => y (l.basis v.1) v.2)

set_option maxHeartbeats 1500000 in
/-- The actual complete chart recovers every original y and z of
one incident group when the chosen basis/failed-basis relations
are supplied. It uses the same original tensor specialization. -/
theorem covers_shared [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (b : ∀ t : Others l.basis,Coeff l t → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hB : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hrel : ∀ k : Fin q,Matrix.mulVec (fun i j => eval x (B i j))
      (y (l.basis (l.failedBasis k)))=fun i => ∑ t : Fin h,a (k,t)*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis t)) i)
    (hnon : ∀ r : Others l.basis,Matrix.mulVec (fun i j => eval x (A i j))
      (y r.val)=fun i => ∑ k,b r k*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis (basisAt l r k))) i)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k))))
    (hgood : ∀ r,r ∉ l.failed → Matrix.mulVec (fun i j => eval x (B i j))
      (y r) ∉ Submodule.span ℂ (Set.range (fun k : Fin h =>
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k)))))
    (hyz : ∀ k r,dotProduct (Matrix.mulVec (fun i j => eval x (A i j))
      (y (l.basis k))) (z r)=0)
    (hzz : ∀ r,dotProduct (Matrix.mulVec (fun i j => eval x (B i j)) (y r)) (z r)=0) :
    ∃ (w : PivotData I J l p N) (u : Params P l w → ℂ),
      (∀ t : P,u (oldLift l w t)=x t) ∧
      eval u (finalDen A B l w) ≠ 0 ∧
        ∀ v,eval u (finalNum A B l w v)=eval u (finalDen A B l w)*actual y z v := by
  classical
  obtain ⟨r,c,hD0,hY0⟩ := GroupBasisPivot.covers_basis A B l.failedBasis x a
    (fun k => y (l.basis k)) p hB hrel
  let x0 := firstPack l c x a y
  have hl0 : x0 ∘ firstLift c=x := rfl
  have he0 (T : I → J → MvPolynomial P ℂ) :
      (fun i j => eval x0 (firstA T c i j))=fun i j => eval x (T i j) := by
    funext i j
    simp only [firstA,eval_rename,hl0]
  have hrank0 : N ≤ Matrix.rank (fun i j => eval x0 (firstA A c i j)) := by
    rw [he0 A]
    exact hA
  have hnon0 : ∀ r : Others l.basis,
      Matrix.mulVec (fun i j => eval x0 (firstA A c i j)) (y r.val)=
      fun i => ∑ k,b r k*Matrix.mulVec (fun i j => eval x0 (firstA A c i j))
        (y (l.basis (basisAt l r k))) i := by
    simpa only [he0 A] using hnon
  obtain ⟨s,e,hD1,hB1,hN1⟩ := GroupNonbasisPivot.covers
    (firstA A c) (firstDen A B l r c) (firstNum A B l r c) (basisAt l)
    x0 b (fun k => y (l.basis k)) (fun t => y t.val)
    hD0 (fun k j => hY0 (k,j)) hrank0 hnon0
  let x1 := GroupNonbasisPivot.pack e x0 b (fun t => y t.val)
  have hl1 : x1 ∘ GroupNonbasisPivot.liftOld (K:=Coeff l) e=x0 := rfl
  have hY1 (i : L) (j : J) :
      eval x1 (secondNum A B l r c s e i j)=
        eval x1 (secondDen A B l r c s e)*y i j := by
    by_cases hh : i ∈ Set.range l.basis
    · simp only [secondNum,dif_pos hh]
      have H := hB1 (Classical.choose hh) j
      rw [Classical.choose_spec hh] at H
      exact H
    · simp only [secondNum,dif_neg hh]
      exact hN1 ⟨i,hh⟩ j
  have he1 (T : I → J → MvPolynomial P ℂ) :
      (fun i j => eval x1 (secondA T l c e i j))=fun i j => eval x (T i j) := by
    funext i j
    simp only [secondA,eval_rename,hl1]
    exact congrFun (congrFun (he0 T) i) j
  have hi1 : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k))) := by
    simpa only [he1 A] using hi
  have hg1 : ∀ t,t ∉ l.failed →
      Matrix.mulVec (fun i j => eval x1 (secondA B l c e i j)) (y t) ∉
        Submodule.span ℂ (Set.range (fun k : Fin h =>
          Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k)))) := by
    simpa only [he1 A,he1 B] using hgood
  have hyz1 : ∀ k t,dotProduct
      (Matrix.mulVec (fun i j => eval x1 (secondA A l c e i j)) (y (l.basis k))) (z t)=0 := by
    simpa only [he1 A] using hyz
  have hzz1 : ∀ t,dotProduct
      (Matrix.mulVec (fun i j => eval x1 (secondA B l c e i j)) (y t)) (z t)=0 := by
    simpa only [he1 B] using hzz
  obtain ⟨s2,e2,hD2,hY2,hZ2⟩ := GroupZPivot.covers
    (secondA A l c e) (secondA B l c e) (secondDen A B l r c s e)
    (secondNum A B l r c s e) l.basis l.failed x1 y z
    hD1 hY1 hi1 hg1 hyz1 hzz1
  let w : PivotData I J l p N := ((r,c),((s,e),(s2,e2)))
  let u := ParallelAffinePivot.pack e2 x1 z
  refine ⟨w,u,?_,hD2,?_⟩
  · intro t
    rfl
  rintro ⟨i,j|j⟩
  · exact hY2 i j
  · exact hZ2 i j

theorem covers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (l : Layout L h q)
    (x : P → ℂ) (a : Fin q × Fin h → ℂ) (b : ∀ t : Others l.basis,Coeff l t → ℂ)
    (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hB : ∀ mu : ℂ,p ≤ Matrix.rank (fun i j => eval x (B i j)-mu*eval x (A i j)))
    (hrel : ∀ k : Fin q,Matrix.mulVec (fun i j => eval x (B i j))
      (y (l.basis (l.failedBasis k)))=fun i => ∑ t : Fin h,a (k,t)*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis t)) i)
    (hnon : ∀ r : Others l.basis,Matrix.mulVec (fun i j => eval x (A i j))
      (y r.val)=fun i => ∑ k,b r k*
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis (basisAt l r k))) i)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k))))
    (hgood : ∀ r,r ∉ l.failed → Matrix.mulVec (fun i j => eval x (B i j))
      (y r) ∉ Submodule.span ℂ (Set.range (fun k : Fin h =>
        Matrix.mulVec (fun i j => eval x (A i j)) (y (l.basis k)))))
    (hyz : ∀ k r,dotProduct (Matrix.mulVec (fun i j => eval x (A i j))
      (y (l.basis k))) (z r)=0)
    (hzz : ∀ r,dotProduct (Matrix.mulVec (fun i j => eval x (B i j)) (y r)) (z r)=0) :
    ∃ (w : PivotData I J l p N) (u : Params P l w → ℂ),
      eval u (finalDen A B l w) ≠ 0 ∧
        ∀ v,eval u (finalNum A B l w v)=eval u (finalDen A B l w)*actual y z v := by
  obtain ⟨w,u,_,hd,hn⟩ := covers_shared A B l x a b y z
    hA hB hrel hnon hi hgood hyz hzz
  exact ⟨w,u,hd,hn⟩

#print axioms covers_shared
#print axioms covers

end ResearchVerification.Friedland.SquareH2.GroupChartComposition
