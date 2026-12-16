import Seven39Terminal
import Seven39Four
import GF3Wide73940Owner0End
import GF3Wide73940Owner1End
import GF3Wide73940Owner2End
import GF3Wide73940Owner3End
import GF3Wide73940Owner4End
import GF3Wide73940Owner5End
import GF3Wide73940Owner6End
import GF3Wide73940Owner7End
import GF3Wide73940Owner8End
import GF3Wide73940Owner9End
import GF3Wide73940Owner10End
namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

theorem owner_at (H : Contacts) (k : Fin 40)
    (T : Mat 143 46) (S : Mat 143 99) (B : Mat 145 143)
    (hp : G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90)) = T)
    (hz : H k * T = 0) (hs : H k * S = 1) (hb : flatCols T S * B = 1) :
    Owner H k := by
  unfold Owner
  rw [hp]
  exact ⟨S,B,hz,hs,hb⟩

theorem owners11 (rest : Fin 10 → Contacts) (k : Fin 11) :
    Owner (grouped (insert4 rest)) (Fin.castLE (by decide : 11 ≤ 40) k) := by
  fin_cases k
  · exact owner_at _ _ (matrix GF3Wide73940Owner0.G 143 46)
      (matrix GF3Wide73940Owner0.S 143 99) (matrix GF3Wide73940Owner0.B 145 143)
      GF3Wide73940Owner0.actual_project GF3Wide73940Owner0.owner_zero
      GF3Wide73940Owner0.owner_section GF3Wide73940Owner0.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner1.G 143 46)
      (matrix GF3Wide73940Owner1.S 143 99) (matrix GF3Wide73940Owner1.B 145 143)
      GF3Wide73940Owner1.actual_project GF3Wide73940Owner1.owner_zero
      GF3Wide73940Owner1.owner_section GF3Wide73940Owner1.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner2.G 143 46)
      (matrix GF3Wide73940Owner2.S 143 99) (matrix GF3Wide73940Owner2.B 145 143)
      GF3Wide73940Owner2.actual_project GF3Wide73940Owner2.owner_zero
      GF3Wide73940Owner2.owner_section GF3Wide73940Owner2.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner3.G 143 46)
      (matrix GF3Wide73940Owner3.S 143 99) (matrix GF3Wide73940Owner3.B 145 143)
      GF3Wide73940Owner3.actual_project GF3Wide73940Owner3.owner_zero
      GF3Wide73940Owner3.owner_section GF3Wide73940Owner3.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner4.G 143 46)
      (matrix GF3Wide73940Owner4.S 143 99) (matrix GF3Wide73940Owner4.B 145 143)
      GF3Wide73940Owner4.actual_project GF3Wide73940Owner4.owner_zero
      GF3Wide73940Owner4.owner_section GF3Wide73940Owner4.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner5.G 143 46)
      (matrix GF3Wide73940Owner5.S 143 99) (matrix GF3Wide73940Owner5.B 145 143)
      GF3Wide73940Owner5.actual_project GF3Wide73940Owner5.owner_zero
      GF3Wide73940Owner5.owner_section GF3Wide73940Owner5.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner6.G 143 46)
      (matrix GF3Wide73940Owner6.S 143 99) (matrix GF3Wide73940Owner6.B 145 143)
      GF3Wide73940Owner6.actual_project GF3Wide73940Owner6.owner_zero
      GF3Wide73940Owner6.owner_section GF3Wide73940Owner6.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner7.G 143 46)
      (matrix GF3Wide73940Owner7.S 143 99) (matrix GF3Wide73940Owner7.B 145 143)
      GF3Wide73940Owner7.actual_project GF3Wide73940Owner7.owner_zero
      GF3Wide73940Owner7.owner_section GF3Wide73940Owner7.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner8.G 143 46)
      (matrix GF3Wide73940Owner8.S 143 99) (matrix GF3Wide73940Owner8.B 145 143)
      GF3Wide73940Owner8.actual_project GF3Wide73940Owner8.owner_zero
      GF3Wide73940Owner8.owner_section GF3Wide73940Owner8.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner9.G 143 46)
      (matrix GF3Wide73940Owner9.S 143 99) (matrix GF3Wide73940Owner9.B 145 143)
      GF3Wide73940Owner9.actual_project GF3Wide73940Owner9.owner_zero
      GF3Wide73940Owner9.owner_section GF3Wide73940Owner9.owner_full
  · exact owner_at _ _ (matrix GF3Wide73940Owner10.G 143 46)
      (matrix GF3Wide73940Owner10.S 143 99) (matrix GF3Wide73940Owner10.B 145 143)
      GF3Wide73940Owner10.actual_project GF3Wide73940Owner10.owner_zero
      GF3Wide73940Owner10.owner_section GF3Wide73940Owner10.owner_full

#print axioms owners11
end RectangularH3.Packed3Fast.Seven39
