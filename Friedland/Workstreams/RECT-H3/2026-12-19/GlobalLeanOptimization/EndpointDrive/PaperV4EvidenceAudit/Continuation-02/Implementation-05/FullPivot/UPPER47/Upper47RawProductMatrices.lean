import Upper47SharedRawChart

namespace RectangularH3.External.Upper47

open MvPolynomial
noncomputable section

variable {G : Type*} (L : MarkedLayout G) (g h : G)

abbrev Cell (g : G) := Fin L.a × Fin (L.width g)

def rawProduct (v : GroupVar L g → PairVar L g h)
    (l : Fin (L.unmarked g)) (i : Cell L g) : MvPolynomial (PairVar L g h) ℤ :=
  X (v (l, Sum.inl i.1)) * X (v (l, Sum.inr i.2))

def rawTargetProduct
    (l : Fin (L.unmarked h)) (i : Cell L h) : MvPolynomial (PairVar L g h) ℤ :=
  X (tgtVar L g h (l, Sum.inl i.1)) * X (tgtVar L g h (l, Sum.inr i.2))

def markPolynomial (k : G) (i : Cell L k) : MvPolynomial (PairVar L g h) ℤ :=
  if L.mark k = some i then 1 else 0

/-- Original source R, with a final coordinate row exactly when marked. -/
def rawR : Matrix (Fin (L.unmarked g) ⊕ {_u : Unit // (L.mark g).isSome})
    (Cell L g) (MvPolynomial (PairVar L g h) ℤ) :=
  fun l i => Sum.elim (fun l => rawProduct L g h (srcVar L g h) l i)
    (fun _ => markPolynomial L g h g i) l

/-- Original target D, with the analogous single coordinate row. -/
def rawD : Matrix (Fin (L.unmarked h) ⊕ {_u : Unit // (L.mark h).isSome})
    (Cell L h) (MvPolynomial (PairVar L g h) ℤ) :=
  fun l i => Sum.elim (fun l => rawTargetProduct L g h l i)
    (fun _ => markPolynomial L g h h i) l

/-- Rows of P are precisely the original private cells i>=k and u>=s;
the marked product is not one of its columns. -/
def rawPrivate (k s : Nat) : Matrix
    {i : Cell L g // k ≤ i.1.val ∧ s ≤ i.2.val}
    (Fin (L.unmarked g)) (MvPolynomial (PairVar L g h) ℤ) :=
  fun i l => rawProduct L g h (srcVar L g h) l i.val

variable {K : Type*} [CommRing K]

theorem read_R_unmarked (x : PairVar L g h → K)
    (l : Fin (L.unmarked g)) (i : Cell L g) :
    eval₂Hom (Int.castRingHom K) x (rawR L g h (.inl l) i) =
      x (srcVar L g h (l, Sum.inl i.1)) * x (srcVar L g h (l, Sum.inr i.2)) := by
  simp [rawR, rawProduct]

theorem read_D_unmarked (x : PairVar L g h → K)
    (l : Fin (L.unmarked h)) (i : Cell L h) :
    eval₂Hom (Int.castRingHom K) x (rawD L g h (.inl l) i) =
      x (tgtVar L g h (l, Sum.inl i.1)) * x (tgtVar L g h (l, Sum.inr i.2)) := by
  simp [rawD, rawTargetProduct]

theorem read_R_mark (x : PairVar L g h → K)
    (l : {_u : Unit // (L.mark g).isSome}) (i : Cell L g) :
    eval₂Hom (Int.castRingHom K) x (rawR L g h (.inr l) i) =
      if L.mark g = some i then 1 else 0 := by
  by_cases hi : L.mark g = some i <;> simp [rawR, markPolynomial, hi]

theorem read_D_mark (x : PairVar L g h → K)
    (l : {_u : Unit // (L.mark h).isSome}) (i : Cell L h) :
    eval₂Hom (Int.castRingHom K) x (rawD L g h (.inr l) i) =
      if L.mark h = some i then 1 else 0 := by
  by_cases hi : L.mark h = some i <;> simp [rawD, markPolynomial, hi]

theorem read_private (x : PairVar L g h → K) (k s : Nat)
    (i : {i : Cell L g // k ≤ i.1.val ∧ s ≤ i.2.val}) (l : Fin (L.unmarked g)) :
    eval₂Hom (Int.castRingHom K) x (rawPrivate L g h k s i l) =
      x (srcVar L g h (l, Sum.inl i.val.1)) * x (srcVar L g h (l, Sum.inr i.val.2)) := by
  simp [rawPrivate, rawProduct]

theorem self_raw_R_D (i : Cell L g)
    (l : Fin (L.unmarked g) ⊕ {_u : Unit // (L.mark g).isSome}) :
    rawR L g g l i = rawD L g g l i := by
  cases l <;> rfl

end

end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.read_R_unmarked
#print axioms RectangularH3.External.Upper47.read_D_mark
#print axioms RectangularH3.External.Upper47.read_private
#print axioms RectangularH3.External.Upper47.self_raw_R_D
