import ElevenComplexOrdered
import ElevenPolynomialMinors

namespace RectangularH3.ElevenCore

/-- Variables identify the actual block, radial product, factor and coordinate.
Using the same block identifier enforces shared data in diagonal tests. -/
abbrev ProductVariable (I : Type*) := I × ℕ × Bool × ℕ

noncomputable def parametricRows {I : Type*} [DecidableEq I]
    (s t : I) (n h m k : ℕ) :
    Matrix (Row n h m k) (Unknown n h m)
      (MvPolynomial (ProductVariable I) ℂ) :=
  fun r p =>
    let j := p.1
    let u := p.2.1
    let v := p.2.2
    let X := fun b a c => MvPolynomial.X (b,a,false,c)
    let Y := fun b a c => MvPolynomial.X (b,a,true,c)
    match r with
    | .inl (a,q) =>
        if j = a then X t q.val u.val * Y t q.val v.val else 0
    | .inr (.inl (a,w)) =>
        if j = a ∧ v = w then X s j.val u.val else 0
    | .inr (.inr (.inl (a,i))) =>
        if s = t ∧ j = a ∧ u = i then Y s j.val v.val else 0
    | .inr (.inr (.inr (.inl (w,i,z)))) =>
        if u.val = i.val ∧ v = z then X s j.val i.val * Y s j.val w.val else 0
    | .inr (.inr (.inr (.inr (w,i,q,z)))) =>
        if u = q ∧ v = z then X s j.val (6+i.val) * Y s j.val w.val else 0

/-- The witness assignment uses the source seed on the source block and
the independent target seed on a distinct target block. -/
def replayAssignment {I : Type*} [DecidableEq I]
    (s : I) (n m : ℕ) (p : ProductVariable I) : ℂ :=
  let w := if p.1 = s then n else m
  let seed := if p.1 = s then 1 else 2001
  if p.2.2.1 then secondInt w seed p.2.1 p.2.2.2
  else firstInt w seed p.2.1 p.2.2.2

theorem parametricRows_replay {I : Type*} [DecidableEq I]
    (s t : I) (n h m k : ℕ)
    (hd : s = t → n = m) :
    (parametricRows s t n h m k).map (MvPolynomial.eval (replayAssignment s n m)) =
      literalMatrixComplex n h m k (decide (s = t)) := by
  classical
  ext r p
  by_cases he : s = t
  · subst t
    have hw := hd rfl
    subst m
    rcases r with a | a
    · rcases a with ⟨j,q⟩
      simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt]
    rcases a with a | a
    · rcases a with ⟨j,w⟩
      simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt]
    rcases a with a | a
    · rcases a with ⟨j,i⟩
      simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt]
    rcases a with ⟨w,i,z⟩ | ⟨w,i,q,z⟩ <;>
      simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt]
  · rcases r with ⟨j,q⟩ | r
    · simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt,
        he, Ne.symm he]
    rcases r with ⟨j,w⟩ | r
    · simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt, he]
    rcases r with ⟨j,i⟩ | r
    · simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt, he]
    rcases r with ⟨w,i,z⟩ | ⟨w,i,q,z⟩ <;>
      simp [parametricRows, replayAssignment, literalMatrixComplex, literalMatrixInt, he]

#print axioms parametricRows_replay

end RectangularH3.ElevenCore
