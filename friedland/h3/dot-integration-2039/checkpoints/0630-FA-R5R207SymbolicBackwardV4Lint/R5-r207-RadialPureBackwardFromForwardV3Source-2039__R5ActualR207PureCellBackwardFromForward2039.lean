import R5ActualR207PureCellForwardBound2039
import R5ActualR207PureCellForwardInverse2039
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin

namespace FACombo.R5

/-- Any exact finite square literal embedding with a checked left inverse
is already a permutation. The other inverse and all its bounds follow
mathematically, so no second enumeration of the same labels is needed.
This applies to every same-size original coordinate/pivot permutation. -/
theorem literal_inverse_from_forward2039 (n:Nat) (f b:Array Nat)
    (bound:∀i:Fin n,f[i.val]!<n)
    (left:∀i:Fin n,b[f[i.val]!]! = i.val) :
    (∀j:Fin n,b[j.val]!<n) ∧ (∀j:Fin n,f[b[j.val]!]! = j.val) := by
  let g:Fin n→Fin n:=fun i=>⟨f[i.val]!,bound i⟩
  have ginj:Function.Injective g := by
    intro i j hij
    have he:f[i.val]! = f[j.val]! := by
      exact congrArg Fin.val hij
    apply Fin.ext
    exact (left i).symm.trans ((congrArg (fun z:Nat=>b[z]!) he).trans (left j))
  letI : Finite (Fin n) := by apply Finite.of_fintype
  have gsurj:Function.Surjective g:=Finite.surjective_of_injective ginj
  have read (j:Fin n) : ∃i:Fin n,f[i.val]! = j.val ∧ b[j.val]! = i.val := by
    obtain ⟨i,hi⟩:=gsurj j
    have he:f[i.val]! = j.val:=congrArg Fin.val hi
    refine ⟨i,he,?_⟩
    rw [←he]
    exact left i
  constructor
  · intro j
    obtain ⟨i,_,hi⟩:=read j
    rw [hi]
    exact i.isLt
  · intro j
    obtain ⟨i,he,hi⟩:=read j
    rw [hi]
    exact he

namespace R5ActualR2072039

theorem cellBackwardBound (i:Fin 273) : cellBackward[i.val]!<273 :=
  (literal_inverse_from_forward2039 273 cellForward cellBackward cellForwardBound cellForwardInverse).1 i

theorem cellBackwardInverse (i:Fin 273) : cellForward[cellBackward[i.val]!]! = i.val :=
  (literal_inverse_from_forward2039 273 cellForward cellBackward cellForwardBound cellForwardInverse).2 i

#print axioms literal_inverse_from_forward2039
#print axioms cellBackwardBound
#print axioms cellBackwardInverse
end R5ActualR2072039
end FACombo.R5
