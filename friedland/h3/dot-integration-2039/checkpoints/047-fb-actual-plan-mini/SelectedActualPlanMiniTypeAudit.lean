import SelectedActualPlanMini2039
open Finset
open scoped BigOperators
example (b m:ℕ) : RectangularH3.Upper.Move.Mat b m= (Fin b→Finset (Fin m)) := rfl
example {a b j:ℕ} {q:Fin b→ℕ} : RectangularH3.Upper.Move.Plan a b j q ↔
    ∀ ell : Fin b, ∃ (p : Fin b → ℕ) (U V : Fin b→Finset (Fin (a-(j+1)))),
      p ell=0 ∧ U ell=∅ ∧ V ell=∅ ∧ j*j≤∑ i,p i ∧
      (∀ t,q ell*(j-(univ.filter (fun i=>t∈V i)).card) ≤ (univ.filter (fun i=>t∈U i)).card) ∧
      ∀ i, i≠ell → Disjoint (U i) (V i) ∧ p i+(V i).card≤q i ∧ p i≤j ∧
        (U i).card+q i≤a ∧ p i+(U i).card+(V i).card+q ell≤a ∧
        p i+(U i).card+(V i).card+1+(j+1+(V i).card-q i)*(q ell-1)≤a := Iff.rfl
example (a b j:ℕ) (o:Fin b) (q p:Fin b→ℕ) (U V:Fin b→Finset (Fin (a-(j+1)))) :
    RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V ↔
      (∀i,q i≤q o) ∧ p o=0 ∧ U o=∅ ∧ V o=∅ ∧ j*j≤∑ i,p i ∧
      (∀t,q o*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) ∧
      ∀i,i≠o→ Disjoint (U i) (V i) ∧ p i+(V i).card≤q i ∧ p i≤j ∧
        p i+(U i).card+(V i).card+q o≤a ∧
        p i+(U i).card+(V i).card+1+(j+1+(V i).card-q i)*(q o-1)≤a := Iff.rfl
example {a b j:ℕ} {o:Fin b} {q p:Fin b→ℕ} {U V:RectangularH3.Upper.Move.Mat b (a-(j+1))}
    (hit:RectangularH3.Upper.Move.V24Integer.firstPlan a b j o q p U V) : RectangularH3.Upper.Move.Plan a b j q := RectangularH3.Upper.Move.V24Integer.everyOutput hit
#check @RectangularH3.Upper.Move.Mat
#check @RectangularH3.Upper.Move.Plan
#check @RectangularH3.Upper.Move.V24Integer.firstPlan
#check @RectangularH3.Upper.Move.V24Integer.everyOutput
#print axioms RectangularH3.Upper.Move.Mat
#print axioms RectangularH3.Upper.Move.Plan
#print axioms RectangularH3.Upper.Move.V24Integer.firstPlan
#print axioms RectangularH3.Upper.Move.V24Integer.everyOutput
