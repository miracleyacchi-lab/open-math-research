import BoxAStreamData131302
import BoxAWindowData141302
import BoxAWindowData151302
import BoxAWindowData161302
import BoxAWindowData171302
import BoxAWindowData181302
import BoxAWindowData191302
import BoxAWindowData201302
import BoxAWindowData211302
import BoxAWindowData221302
import BoxAWindowData231302
import BoxAWindowData241302
import Lean.Elab.Tactic.Omega
namespace RectangularH3.Backwards107
def boxAMixedNumericCode1302 (a b : Nat) : Nat :=
  match a with
  | 13 => boxAStreamCode131302 b
  | 14 => boxAWindowCode141302 b
  | 15 => boxAWindowCode151302 b
  | 16 => boxAWindowCode161302 b
  | 17 => boxAWindowCode171302 b
  | 18 => boxAWindowCode181302 b
  | 19 => boxAWindowCode191302 b
  | 20 => boxAWindowCode201302 b
  | 21 => boxAWindowCode211302 b
  | 22 => boxAWindowCode221302 b
  | 23 => boxAWindowCode231302 b
  | 24 => boxAWindowCode241302 b
  | _ => 0
theorem boxAMixedAllNumericCheck1302 {a b : Nat} (ha : 13≤a) (hA : a≤24) (hab : a≤b) (hb : b≤64) :
    boxANumWidth1302 a b (boxAMixedNumericCode1302 a b)=true := by
  have h : a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact boxAStreamWidthAll13_sound1302 hab hb
  · exact boxAWindowWidthAll14_sound1302 hab hb
  · exact boxAWindowWidthAll15_sound1302 hab hb
  · exact boxAWindowWidthAll16_sound1302 hab hb
  · exact boxAWindowWidthAll17_sound1302 hab hb
  · exact boxAWindowWidthAll18_sound1302 hab hb
  · exact boxAWindowWidthAll19_sound1302 hab hb
  · exact boxAWindowWidthAll20_sound1302 hab hb
  · exact boxAWindowWidthAll21_sound1302 hab hb
  · exact boxAWindowWidthAll22_sound1302 hab hb
  · exact boxAWindowWidthAll23_sound1302 hab hb
  · exact boxAWindowWidthAll24_sound1302 hab hb
#print axioms boxAMixedAllNumericCheck1302
end RectangularH3.Backwards107
