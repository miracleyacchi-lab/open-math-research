import Target

namespace RectangularH3.LowDeficit.ThirdReducedTail
open scoped BigOperators

def Kpilot (i : Fin 13) : Nat := if i.val < 4 then 3 else 4

def donors (s : Fin 4) : Array Nat :=
  (#[#[4,5,6], #[0,4,5], #[0,1,4], #[0,1,2]] : Array (Array Nat))[s.val]?.getD #[]

def table (s : Fin 4) : Array (Array Nat) :=
  (#[#[#[0,0,2,2,0,2,2,3,1,0,0,2,2],#[1,1,1,1,2,0,0,2,3,3,2,0,0],
       #[2,2,0,0,0,0,0,0,1,2,3,3,3]],
     #[#[0,0,1,2,2,2,3,3,1,0,0,1,2],#[0,1,1,1,0,0,2,2,3,3,2,1,0],
       #[1,2,1,0,0,0,0,0,1,2,3,3,3]],
     #[#[0,0,0,2,2,3,3,3,1,0,0,1,2],#[0,0,1,1,0,2,2,2,3,3,2,1,0],
       #[1,1,2,0,0,0,0,0,1,2,3,3,3]],
     #[#[0,0,1,0,2,3,3,3,1,0,0,2,2],#[0,0,0,1,2,2,2,2,3,3,2,0,0],
       #[1,1,0,2,1,0,0,0,1,2,3,3,3]]] : Array (Array (Array Nat)))[s.val]?.getD #[]

def routed (s : Fin 4) (d : Fin 3) (g : Fin 13) : Nat :=
  ((table s)[d.val]?.getD #[])[g.val]?.getD 0

def donor (s : Fin 4) (d : Fin 3) : Fin 13 :=
  Fin.ofNat 13 ((donors s)[d.val]?.getD 0)

def isActive (s : Fin 4) (g : Fin 13) : Bool :=
  (List.finRange 3).any fun d => donor s d == g

theorem pilot_actual_route_capacity :
    (∀ (s : Fin 4), Function.Injective (donor s)) ∧
    (∀ (s : Fin 4) (d : Fin 3), (∑ g : Fin 13, routed s d g) ≤ 21-Kpilot (donor s d)-1) ∧
    (∀ (s : Fin 4) (d : Fin 3), routed s d (donor s d) = 0) ∧
    (∀ (s : Fin 4) (d : Fin 3) (g : Fin 13), routed s d g ≤ Kpilot g-1) ∧
    (∀ (s : Fin 4) (g : Fin 13),
      (∑ d : Fin 3, routed s d g) =
        if isActive s g then Kpilot g-2 else 2*Kpilot g-3) := by
  decide +kernel

#print axioms pilot_actual_route_capacity
end RectangularH3.LowDeficit.ThirdReducedTail
