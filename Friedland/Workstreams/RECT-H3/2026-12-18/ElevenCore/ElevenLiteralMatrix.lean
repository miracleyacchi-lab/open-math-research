import ElevenMatrixBridge

namespace RectangularH3.ElevenCore

abbrev Row (n h m k : ℕ) :=
  (Fin (8*n-h) × Fin (8*m-k)) ⊕
  ((Fin (8*n-h) × Fin m) ⊕
  ((Fin (8*n-h) × Fin 8) ⊕
  ((Fin n × Fin 6 × Fin m) ⊕
   (Fin n × Fin 2 × Fin 8 × Fin m))))

/-- The five families of rows in core8.py. Off-diagonal tests
include harmless zero rows in place of diagonal-only equations. -/
def literalMatrix (n h m k : ℕ) (diag : Bool) :
    Matrix (Row n h m k) (Unknown n h m) F :=
  fun r p =>
    let j := p.1
    let u := p.2.1
    let v := p.2.2
    let t := if diag then 1 else 2001
    match r with
    | .inl (s,q) =>
        if j = s then first m t q.val u.val * second m t q.val v.val else 0
    | .inr (.inl (s,w)) =>
        if j = s ∧ v = w then first n 1 j.val u.val else 0
    | .inr (.inr (.inl (s,i))) =>
        if diag = true ∧ j = s ∧ u = i then second n 1 j.val v.val else 0
    | .inr (.inr (.inr (.inl (w,i,z)))) =>
        if u.val = i.val ∧ v = z then
          first n 1 j.val i.val * second n 1 j.val w.val else 0
    | .inr (.inr (.inr (.inr (w,i,q,z)))) =>
        if u = q ∧ v = z then
          first n 1 j.val (6+i.val) * second n 1 j.val w.val else 0

/-- The finite suite contains thirteen distinct-block and five diagonal tests. -/
def testSuite : List (ℕ × ℕ × ℕ × ℕ × Bool) :=
  [(1,3,1,3,false),(1,3,1,3,true),(1,3,3,10,false),
   (3,10,1,3,false),(3,10,3,10,false),(3,10,3,10,true),(3,10,2,7,false),
   (2,7,3,10,false),(2,7,2,7,false),(2,7,2,7,true),(2,7,3,11,false),
   (3,11,2,7,false),(3,11,3,11,false),(3,11,3,11,true),(3,11,1,4,false),
   (1,4,3,11,false),(1,4,1,4,false),(1,4,1,4,true)]

theorem testSuite_length : testSuite.length = 18 := by decide

end RectangularH3.ElevenCore
