import ElevenIntegerRadial
import ElevenLiteralMatrix

namespace RectangularH3.ElevenCore

def literalMatrixInt (n h m k : ℕ) (diag : Bool) :
    Matrix (Row n h m k) (Unknown n h m) ℤ :=
  fun r p =>
    let j := p.1
    let u := p.2.1
    let v := p.2.2
    let t := if diag then 1 else 2001
    match r with
    | .inl (s,q) =>
        if j = s then firstInt m t q.val u.val * secondInt m t q.val v.val else 0
    | .inr (.inl (s,w)) =>
        if j = s ∧ v = w then firstInt n 1 j.val u.val else 0
    | .inr (.inr (.inl (s,i))) =>
        if diag = true ∧ j = s ∧ u = i then secondInt n 1 j.val v.val else 0
    | .inr (.inr (.inr (.inl (w,i,z)))) =>
        if u.val = i.val ∧ v = z then
          firstInt n 1 j.val i.val * secondInt n 1 j.val w.val else 0
    | .inr (.inr (.inr (.inr (w,i,q,z)))) =>
        if u = q ∧ v = z then
          firstInt n 1 j.val (6+i.val) * secondInt n 1 j.val w.val else 0

theorem literalMatrixInt_mod (n h m k : ℕ) (diag : Bool) :
    (literalMatrixInt n h m k diag).map (Int.castRingHom F) =
      literalMatrix n h m k diag := by
  ext r p
  rcases r with ⟨s,q⟩ | r
  · by_cases hh : p.1 = s <;>
      simp [literalMatrixInt, literalMatrix, hh, firstInt_mod, secondInt_mod]
  rcases r with ⟨s,w⟩ | r
  · by_cases hh : p.1 = s ∧ p.2.2 = w <;>
      simp [literalMatrixInt, literalMatrix, hh, firstInt_mod]
  rcases r with ⟨s,i⟩ | r
  · by_cases hh : diag = true ∧ p.1 = s ∧ p.2.1 = i <;>
      simp [literalMatrixInt, literalMatrix, hh, secondInt_mod]
  rcases r with ⟨w,i,z⟩ | ⟨w,i,q,z⟩
  · by_cases hh : p.2.1.val = i.val ∧ p.2.2 = z <;>
      simp [literalMatrixInt, literalMatrix, hh, firstInt_mod, secondInt_mod]
  · by_cases hh : p.2.1 = q ∧ p.2.2 = z <;>
      simp [literalMatrixInt, literalMatrix, hh, firstInt_mod, secondInt_mod]

def concreteMinorInt (n h m k N : ℕ) (diag : Bool) (selected : List ℕ) :
    Matrix (Fin N) (Fin N) ℤ :=
  let rs := (rowOrder n h m k).toArray
  let cs := (columnOrder n h m).toArray
  let ss := selected.toArray
  fun i j =>
    match ss[i.val]? with
    | none => 0
    | some r =>
      match rs[r]?, cs[j.val]? with
      | some rr, some cc => literalMatrixInt n h m k diag rr cc
      | _, _ => 0

theorem concreteMinorInt_mod (n h m k N : ℕ) (diag : Bool) (selected : List ℕ) :
    (concreteMinorInt n h m k N diag selected).map (Int.castRingHom F) =
      concreteMinor n h m k N diag selected := by
  ext i j
  simp only [Matrix.map_apply, concreteMinorInt, concreteMinor]
  split
  · simp
  · split <;> simp_all [← literalMatrixInt_mod]

#print axioms literalMatrixInt_mod
#print axioms concreteMinorInt_mod

end RectangularH3.ElevenCore
