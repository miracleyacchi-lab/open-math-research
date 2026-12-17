import WideOwnerGeneric88
import WideActualCapacity90
import WideRemainingCapacity91

/-! The endpoint capacities need no assumed owner independence. It is
proved for the named physical marks and feeds the original label schedules. -/
namespace RectangularH3.FortyEight.Wide67
open Module Matrix MvPolynomial
noncomputable section
variable {a b r s m L Y W F N E P : ℕ}
variable {η ι : Type} {O : Finset (Fin r)} [Fintype ι]

theorem paper_owner_open93 (o : Fin (s+m) ↪ {i : Fin r // i ∈ O}) (ha : s+m ≤ a) :
    Contact.Generic (fun z : PriorCoordinates a b O η → ℂ =>
      LinearIndependent ℂ (fun (i : Fin (s+m)) (k : Fin a) => z (.inl (o i,.inl k)))) :=
  (ownerFirst_open88 o ha).mono fun z hz => by
    have he : ((ownerFirst88 o).map (eval z)).col =
        (fun (i : Fin (s+m)) (k : Fin a) => z (.inl (o i,.inl k))) := by
      funext i k
      change eval z (firstP (o i) k) = _
      rw [firstP, eval_X]
    rwa [← he]

theorem checked_left_capacity93 (C : Finset (Fin r))
    (o : Fin (s+m) ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η)
    (ha : s+m ≤ a) (hs : 1 ≤ s) (hL : L+2=a+b) (hW : W=s*(s-1))
    (hE : E=s*L+Y) (hr : r+E=a*b) (hF : F+N=r)
    (hP : P≤Y+W) (hN : m*L≤N)
    (hcount : (C \ O).card+(Fintype.card ι+1)+(s+m)≤F+P) :
    Contact.Generic (fun z =>
      finrank ℂ (oldSpace (leftOld84 o Q β u v τ) z) + (C \ O).card ≤ a*b) :=
  generic_left_capacity90 o Q β u v τ (paper_owner_open93 o ha)
    hs hL hW hE hr hF hP hN hcount

theorem checked_right_capacity93 (C : Finset (Fin r))
    (o : Fin (s+m) ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (α : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η)
    (ha : s+m ≤ a) (hs : 1 ≤ s) (hL : L+2=a+b) (hW : W=s*(s-1))
    (hE : E=s*L+Y) (hr : r+E=a*b) (hF : F+N=r)
    (hP : P≤Y+W) (hN : m*L≤N)
    (hcount : (C \ O).card+(Fintype.card ι+1)+(s+m)≤F+P) :
    Contact.Generic (fun z =>
      finrank ℂ (oldSpace (rightOld85 o Q α u v τ) z) + (C \ O).card ≤ a*b) :=
  generic_right_capacity91 o Q α u v τ (paper_owner_open93 o ha)
    hs hL hW hE hr hF hP hN hcount

theorem checked_interior_capacity93 (C : Finset (Fin r))
    (o : Fin (s+m) ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (α β : {i : Fin r // i ∈ O})
    (ha : s+m ≤ a) (hs : 1 ≤ s) (hL : L+2=a+b) (hW : W=s*(s-1))
    (hE : E=s*L+Y) (hr : r+E=a*b) (hF : F+N=r)
    (hP : P≤Y+W) (hN : m*L≤N)
    (hcount : (C \ O).card+(Fintype.card ι+1)+(s+m)≤F+P) :
    Contact.Generic (fun z =>
      finrank ℂ (oldSpace (nonEndOld85 o Q α β) z) + (C \ O).card ≤ a*b) :=
  generic_nonEnd_capacity91 o Q α β (paper_owner_open93 o ha)
    hs hL hW hE hr hF hP hN hcount

#print axioms checked_left_capacity93
#print axioms checked_right_capacity93
#print axioms checked_interior_capacity93
end
end RectangularH3.FortyEight.Wide67
