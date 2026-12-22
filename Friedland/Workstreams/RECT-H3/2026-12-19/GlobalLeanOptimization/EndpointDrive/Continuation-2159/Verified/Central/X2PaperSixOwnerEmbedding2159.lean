import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Equiv.Basic

namespace RectangularH3.X2

/-- Original k=2 order j,i,p,g,i.Out,g.Out = j+(0,1,2,3,4,6)
with p=g−1. These six physical owner names are distinct even across
the cyclic seam. No relabeling changes the receiver or adjacent bank. -/
theorem x2_paper_six_owner_embedding2159 {a : ℕ} [NeZero a] (ha : 7≤a)
    (j : Fin a) :
    ∃ e : Fin 6 ↪ Fin a,
      e 0=j ∧ e 1=j+1 ∧ e 2=j+2 ∧ e 3=j+3 ∧ e 4=j+4 ∧ e 5=j+6 := by
  let s (t : Fin 6) : ℕ := if t.val=5 then 6 else t.val
  have hs (t : Fin 6) : s t<a := by
    dsimp [s]
    split <;> omega
  let u : Fin 6 ↪ Fin a := ⟨fun t=> ⟨s t,hs t⟩,by
    intro x y h
    have hxy : s x=s y := congrArg Fin.val h
    apply Fin.ext
    dsimp [s] at hxy
    split at hxy <;> split at hxy <;> omega⟩
  let e : Fin 6 ↪ Fin a := ⟨fun t=>j+u t,fun _ _ h=>u.injective (add_left_cancel h)⟩
  have hr (t : Fin 6) : u t=Fin.ofNat a (s t) := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (hs t)).symm
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · change j+u 0=j
    exact (congrArg (j+·) (hr 0)).trans (add_zero _)
  · change j+u 1 = j+1
    exact congrArg (j+·) (hr 1)
  · change j+u 2 = j+2
    exact congrArg (j+·) (hr 2)
  · change j+u 3 = j+3
    exact congrArg (j+·) (hr 3)
  · change j+u 4 = j+4
    exact congrArg (j+·) (hr 4)
  · change j+u 5 = j+6
    exact congrArg (j+·) (hr 5)

#print axioms x2_paper_six_owner_embedding2159
end RectangularH3.X2
