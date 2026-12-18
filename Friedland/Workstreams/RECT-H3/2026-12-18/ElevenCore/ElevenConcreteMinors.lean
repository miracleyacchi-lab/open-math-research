import ElevenRowOrder
import ElevenSelectedRows
import ElevenAllInverses

namespace RectangularH3.ElevenCore

/-- Explicit column ordering of the original replay. -/
def columnOrder (n h m : ℕ) : List (Unknown n h m) :=
  (List.finRange (8*n-h)).flatMap fun j =>
    (List.finRange 8).flatMap fun u =>
      (List.finRange m).map fun v => (j,u,v)

/-- Missing indices are assigned zero, so malformed certificate data cannot
create a nonzero coefficient from outside the literal matrix. -/
def concreteMinor (n h m k N : ℕ) (diag : Bool) (selected : List ℕ) :
    Matrix (Fin N) (Fin N) F :=
  let rs := (rowOrder n h m k).toArray
  let cs := (columnOrder n h m).toArray
  let ss := selected.toArray
  fun i j =>
    match ss[i.val]? with
    | none => 0
    | some r =>
      match rs[r]?, cs[j.val]? with
      | some rr, some cc => literalMatrix n h m k diag rr cc
      | _, _ => 0

def actualMinor0 := concreteMinor 1 3 1 3 40 false selectedRows0

def actualMinor1 := concreteMinor 1 3 1 3 40 true selectedRows1

def actualMinor2 := concreteMinor 1 3 3 10 120 false selectedRows2

def actualMinor3 := concreteMinor 3 10 1 3 112 false selectedRows3

def actualMinor4 := concreteMinor 3 10 3 10 336 false selectedRows4

def actualMinor5 := concreteMinor 3 10 3 10 336 true selectedRows5

def actualMinor6 := concreteMinor 3 10 2 7 224 false selectedRows6

def actualMinor7 := concreteMinor 2 7 3 10 216 false selectedRows7

def actualMinor8 := concreteMinor 2 7 2 7 144 false selectedRows8

def actualMinor9 := concreteMinor 2 7 2 7 144 true selectedRows9

def actualMinor10 := concreteMinor 2 7 3 11 216 false selectedRows10

def actualMinor11 := concreteMinor 3 11 2 7 208 false selectedRows11

def actualMinor12 := concreteMinor 3 11 3 11 312 false selectedRows12

def actualMinor13 := concreteMinor 3 11 3 11 312 true selectedRows13

def actualMinor14 := concreteMinor 3 11 1 4 104 false selectedRows14

def actualMinor15 := concreteMinor 1 4 3 11 96 false selectedRows15

def actualMinor16 := concreteMinor 1 4 1 4 32 false selectedRows16

def actualMinor17 := concreteMinor 1 4 1 4 32 true selectedRows17

end RectangularH3.ElevenCore
