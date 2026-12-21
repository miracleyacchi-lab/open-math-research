import D8PhysicalPools2018
import OddSecondOverlap1000

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators
noncomputable section

abbrev T2232 := Fin 7 ⊕ Fin 6
def widths2232 (t : Fin 6) : Nat := if t.val < 2 then 7 else 6
def S2232 : T2232 → Type
  | .inl _ => LinkedIndex1920
  | .inr t => Fin (widths2232 t)
def J2232 : T2232 → Type
  | .inl _ => Fin 8
  | .inr _ => Unit

instance (t : T2232) : Fintype (S2232 t) := by
  cases t <;> dsimp [S2232] <;> infer_instance
instance (t : T2232) : Fintype (J2232 t) := by
  cases t <;> dsimp [J2232] <;> infer_instance

def slotEq2232 : (Σ t, S2232 t) ≃ Fin 437 :=
  Fintype.equivOfCardEq (by decide +kernel)
def rowEq2232 : (Σ t, J2232 t) ≃ Fin 62 :=
  Fintype.equivOfCardEq (by decide +kernel)

def slots2232 (t : T2232) : S2232 t ↪ Fin 437 :=
  ⟨fun u => slotEq2232 ⟨t,u⟩, fun _ _ h => by cases slotEq2232.injective h; rfl⟩

def stencil2232 : (t : T2232) → J2232 t → S2232 t → ℂ
  | .inl _, i, j => linkedL1920 i j
  | .inr _, _, _ => 1

theorem move_witness2232 {S J : Type*} [Fintype S] [Fintype J]
    (a b : S ↪ Fin 437) (L : J → S → ℂ)
    (x : Fin 437 → Fin 13 → ℂ) (y : Fin 437 → Fin 38 → ℂ)
    (h : GaleDirect a L x y) :
    ∃ x' : Fin 437 → Fin 13 → ℂ, ∃ y' : Fin 437 → Fin 38 → ℂ,
      GaleDirect b L x' y' := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair b a b.injective a.injective
  have he : π.symm ∘ (a : S → Fin 437) = b := by
    funext j
    exact π.symm_apply_eq.mpr (hπ j).symm
  refine ⟨fun p => x (π p), fun p => y (π p), ?_⟩
  simpa only [he, Equiv.refl_apply] using
    gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 38)) π h

end
end RectangularH3.D8Representative
