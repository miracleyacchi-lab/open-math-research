import FBHallRows
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example {I:Type*} [Fintype I] (a j E:ℕ) (o:I) (q p u v:I→ℕ) :
    HallRows a j E o q p u v ↔
      let m:=a-(j+1)
      let d:=q o
      1≤m ∧ 1≤d ∧ (∀i,0<q i) ∧ (∀i,q i≤d) ∧ p o=0 ∧ u o=0 ∧ v o=0 ∧
      (∑i,q i)=E+j+1 ∧ j*j≤∑i,p i ∧ (∀i,u i+v i≤m) ∧
      (∀i,i≠o→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
        p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
      balancedHallTest m d j u v := Iff.rfl
example {I K:Type*} [Fintype I] [Fintype K] {m d j:ℕ} {u v:I→ℕ}
    (h:balancedHallTest m d j u v) :
    balancedHallTest m d j (Sum.elim u (fun _:K=>0)) (Sum.elim v (fun _:K=>0)) := balanced_hall_neutral h
example {I K:Type*} [Fintype I] [Fintype K] {a j E:ℕ} {o:I} {q p u v:I→ℕ}
    (h:HallRows a j E o q p u v) (Q:K→ℕ) (ha:q o≤a)
    (hp:∀x,0<Q x) (top:∀x,Q x≤q o) (row:∀x,1+(j+1-Q x)*(q o-1)≤a) :
    HallRows a j (E+∑x,Q x) (Sum.inl o:Sum I K) (Sum.elim q Q)
      (Sum.elim p (fun _:K=>0)) (Sum.elim u (fun _:K=>0)) (Sum.elim v (fun _:K=>0)) := hallRows_neutral h Q ha hp top row
#check @HallRows
#check @balanced_hall_neutral
#check @hallRows_neutral
#print axioms HallRows
#print axioms balanced_hall_neutral
#print axioms hallRows_neutral
