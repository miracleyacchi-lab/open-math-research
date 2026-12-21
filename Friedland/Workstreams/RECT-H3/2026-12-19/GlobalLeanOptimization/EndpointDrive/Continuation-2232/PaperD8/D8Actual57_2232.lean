import D8PoolSelect2232
import D8SelectedGale2123
import D8LinkedCommonOpen2018
import D8NormalBound2018
import D8LinkedActualWitness2123

namespace RectangularH3.D8Representative
open Gale Nodal D8Arm1552 D8Coordinate1522

def initialPhysical2232 : Fin 15 ↪ Fin 437 where
  toFun i := rawMark ⟨i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j hij
    have hh := labelEquiv.injective hij
    exact Fin.ext (congrArg (fun k : Fin 57 => k.val) (Sum.inr.inj hh))

theorem initial_slots2232 : initialPhysical2232 ∘ d8Slots2018 =
    rawMark ∘ linkedPos1920 := by
  funext u
  rcases u with u|⟨t,i⟩
  · cases u
    rfl
  · rcases i with i|i
    · rfl
    · cases i
      rfl

theorem actual_gale_57_2232 :
    ∃ e : LinkedIndex1920 ↪ Fin 437, ∃ x : Fin 437 → Fin 13 → ℂ,
      ∃ y : Fin 437 → Fin 38 → ℂ,
        GaleDirect e (fun i j => (linkedL1920 i j : ℂ)) x y := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have h := linked_actual_15_2123
  rw [← initial_slots2232] at h
  have ho := linked_all_pools_generic2018 d8Slots2018 initialPhysical2232
    d8Pool2018 _ _ h
  obtain ⟨s, hs⟩ := linked_owner_direct_fin7_2018 _ _ _ h (0 : Fin 8)
  have hd := generic_d8_normal_le_2018 s ⟨_, _, hs⟩
  obtain ⟨z, hz, hdim⟩ := (ho.and hd).nonempty
  let p (t j : Fin 8) (o : Fin 6 ⊕ Unit) :=
    d8Pool2018 t (d8LocalPrivate2232 j o)
  have hz' (t : Fin 8) : GaleDirect (linkedSlot2018 (436 : Fin 437) (p t))
      (fun i j => (linkedL1920 i j : ℂ)) (Xat z) (Yat z) := by
    have he : linkedSlot2018 (436 : Fin 437) (p t) = d8Pool2018 t ∘ d8Slots2018 := by
      funext u
      rcases u with u|⟨k,j⟩
      · cases u
        exact (d8Pool_shared2018 t).symm
      · rfl
    rw [he]
    exact hz t
  obtain ⟨pick, hp⟩ := selected_gale2123 z 436 p hz' (hdim 436)
  exact ⟨d8Selected2232 pick, Xat z, Yat z, hp⟩

#print axioms actual_gale_57_2232
end RectangularH3.D8Representative
