import X2ActualNormalizedReceiver0203
import X2MarkedDiagonal1352
import Mathlib.Data.Complex.Basic

namespace RectangularH3.X2

variable {G : Type} {B Q T : G → Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
local notation "F" => Site0203 B Q T

/-- Specialize the initially free slopes on the original finite sites,
before constructing the physical (77) frames. These are not new slopes
inserted into a later H0/rank witness. -/
noncomputable def x2InitialOwnerSlope1818 (u : G) (l : F u) : ℂ :=
  ↑((Fintype.equivFin (F u) l).val + 1)

theorem x2_initial_owner_slope_guards1818 (star : ∀u,Q u ⊕ T u) :
    let s := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
    (∀u,Function.Injective (s u)) ∧ (∀u l,s u l ≠ 0) ∧
      (∀u (i : B u),s u (.inl i) ≠ s u (.inr (star u))) ∧
      (∀u,Function.Injective (markedPhysicalDiagonal1352 (s u) 0)) ∧
      (∀u,Function.Injective
        (markedPhysicalDiagonal1352 (s u) (s u (.inr (star u))))) := by
  intro s
  have hs (u : G) : Function.Injective (s u) := by
    intro i j h
    have he : (Fintype.equivFin (F u) i).val + 1 =
        (Fintype.equivFin (F u) j).val + 1 := Nat.cast_injective h
    exact (Fintype.equivFin (F u)).injective (Fin.ext (Nat.add_right_cancel he))
  have h0 (u : G) (i : F u) : s u i ≠ 0 := by
    intro h
    change (((Fintype.equivFin (F u) i).val + 1 : ℕ) : ℂ) = 0 at h
    have hz : (Fintype.equivFin (F u) i).val + 1 = 0 := Nat.cast_injective (R:=ℂ) (h.trans Nat.cast_zero.symm)
    omega
  have hstar (u : G) (i : B u) : s u (.inl i) ≠ s u (.inr (star u)) :=
    fun h => Sum.inl_ne_inr (hs u h)
  exact ⟨hs,h0,hstar,
    fun u => (marked_physical_diagonal_read1352 (s u) 0 (fun i => h0 u (.inl i))).1,
    fun u => (marked_physical_diagonal_read1352 (s u) _ (hstar u)).1⟩

#print axioms x2_initial_owner_slope_guards1818
end RectangularH3.X2
