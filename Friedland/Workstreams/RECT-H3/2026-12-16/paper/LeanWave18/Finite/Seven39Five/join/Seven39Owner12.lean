import Seven39Five
import GF3Wide73940Owner11End

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

theorem owner11 (rest : Fin 10 → Contacts) : Owner (grouped (insert5 rest)) 11 :=
  owner_at _ _ (matrix GF3Wide73940Owner11.G 143 46)
      (matrix GF3Wide73940Owner11.S 143 99) (matrix GF3Wide73940Owner11.B 145 143)
      GF3Wide73940Owner11.actual_project GF3Wide73940Owner11.owner_zero
      GF3Wide73940Owner11.owner_section GF3Wide73940Owner11.owner_full

theorem terminal_5_12 (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 12 ≤ k.val → Owner (grouped (insert5 rest)) k) : GridSpan 7 39 40 130 := by
  apply terminal_5_11 rest hw
  intro k hk
  by_cases hg : 12 ≤ k.val
  · exact ho k hg
  · have h : k = 11 := Fin.ext (show k.val = 11 by omega)
    rw [h]
    exact owner11 rest

#print axioms owner11
#print axioms terminal_5_12
end RectangularH3.Packed3Fast.Seven39
