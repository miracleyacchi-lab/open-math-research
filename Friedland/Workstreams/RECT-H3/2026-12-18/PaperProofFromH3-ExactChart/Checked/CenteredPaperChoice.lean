import CenteredMaskSelector

namespace RectangularH3.Centered.MaskChoice

def paperTail (m d y : Nat) : Nat :=
  let q := min d (m-d-1)
  if q = d-1 && y % 2 == 1 then q-1 else q

def paperTokens (m d q : Nat) : List (Nat × Nat) :=
  (List.range d).map (fun j => (m-q+d-1-2*j,j)) ++
  (List.range q).map (fun j => (d+q-1-2*j,m-q+j))

def tokenOrder (x y : Nat × Nat) : Bool :=
  x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)

def paperForced (m d q ka kb : Nat) : List (Nat × Nat) :=
  if min ka kb ≤ d then (paperTokens m d q).filter (fun p => p.2 == 0 || p.2 == m-q)
  else []

def paperFree (m d q ka kb : Nat) : List (Nat × Nat) :=
  let tokens := paperTokens m d q
  let free := if min ka kb ≤ d then tokens.filter (fun p => !(p.2 == 0 || p.2 == m-q))
    else tokens
  (free.mergeSort tokenOrder).reverse

def paperDebit (m d q ka kb : Nat) : Nat :=
  if ka ≤ d then ((paperForced m d q ka kb).map Prod.fst).sum else 0

/-- The concrete arithmetic candidate: same locked token rule and
same reverse lexicographic skip/take decisions as the archived search. -/
def paperMask (m d ka kb y : Nat) : Nat :=
  let q := paperTail m d y
  let locked := if ka ≤ d then (paperForced m d q ka kb).map Prod.snd else []
  selectorMask locked (paperFree m d q ka kb) (y-paperDebit m d q ka kb)

theorem paper_selected_mass (m d ka kb y : Nat)
    (hdebit : paperDebit m d (paperTail m d y) ka kb ≤ y)
    (hbit : (bits ((paperFree m d (paperTail m d y) ka kb).map Prod.fst)).testBit
        (y-paperDebit m d (paperTail m d y) ka kb) = true) :
    paperDebit m d (paperTail m d y) ka kb +
      value (paperFree m d (paperTail m d y) ka kb)
        (choose (paperFree m d (paperTail m d y) ka kb)
          (y-paperDebit m d (paperTail m d y) ka kb)) = y := by
  rw [choose_exact _ _ hbit]
  omega

#print axioms paper_selected_mass
end RectangularH3.Centered.MaskChoice
