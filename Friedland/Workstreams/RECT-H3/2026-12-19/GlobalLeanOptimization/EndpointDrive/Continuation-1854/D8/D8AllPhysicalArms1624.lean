import D8ArmChunk0to41624
import D8ArmChunk4to121624
import D8ArmChunk12to201624
import D8ArmChunk20to281624
import D8ArmChunk28to361624
import D8ArmChunk36to441624
import D8ArmChunk44to521624
import D8ArmChunk52to571624
namespace RectangularH3.D8Arm1552
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
theorem all_physical_arms1624 (m : Fin 57) : ArmValid1624 m := by
  by_cases hh4 : m.val < 4
  · let i : Fin 4 := ⟨m.val-0, by have := m.isLt; omega⟩
    have he : (⟨0+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk0to4_1624 i
  by_cases hh12 : m.val < 12
  · let i : Fin 8 := ⟨m.val-4, by have := m.isLt; omega⟩
    have he : (⟨4+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk4to12_1624 i
  by_cases hh20 : m.val < 20
  · let i : Fin 8 := ⟨m.val-12, by have := m.isLt; omega⟩
    have he : (⟨12+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk12to20_1624 i
  by_cases hh28 : m.val < 28
  · let i : Fin 8 := ⟨m.val-20, by have := m.isLt; omega⟩
    have he : (⟨20+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk20to28_1624 i
  by_cases hh36 : m.val < 36
  · let i : Fin 8 := ⟨m.val-28, by have := m.isLt; omega⟩
    have he : (⟨28+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk28to36_1624 i
  by_cases hh44 : m.val < 44
  · let i : Fin 8 := ⟨m.val-36, by have := m.isLt; omega⟩
    have he : (⟨36+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk36to44_1624 i
  by_cases hh52 : m.val < 52
  · let i : Fin 8 := ⟨m.val-44, by have := m.isLt; omega⟩
    have he : (⟨44+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
    exact he ▸ armChunk44to52_1624 i
  let i : Fin 5 := ⟨m.val-52, by have := m.isLt; omega⟩
  have he : (⟨52+i.val, by have := i.isLt; omega⟩ : Fin 57) = m := Fin.ext (by dsimp [i]; omega)
  exact he ▸ armChunk52to57_1624 i
#print axioms all_physical_arms1624
end RectangularH3.D8Arm1552
