import BandArmNWords01522
import BandArmNWords171522
import BandArmNWords341522
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
def word (w : Fin 51) : Nat :=
  if h : w.val < 17 then Tile0.word ⟨w.val,h⟩
  else if h' : w.val < 34 then Tile17.word ⟨w.val-17,by omega⟩
  else Tile34.word ⟨w.val-34,by omega⟩
theorem words_read (w : Fin 51) : pack beta (List.ofFn (nn w)) = word w := by
  unfold word
  split
  · rename_i h
    simpa only [Tile0.idx, Nat.zero_add] using Tile0.read ⟨w.val,h⟩
  · rename_i h
    split
    · rename_i h'
      let i : Fin 17 := ⟨w.val-17,by omega⟩
      have hi : Tile17.idx i = w := by apply Fin.ext; change 17+(w.val-17)=w.val; omega
      simpa only [hi] using Tile17.read i
    · rename_i h'
      let i : Fin 17 := ⟨w.val-34,by omega⟩
      have hi : Tile34.idx i = w := by apply Fin.ext; change 34+(w.val-34)=w.val; omega
      simpa only [hi] using Tile34.read i
#print axioms words_read
end RectangularH3.BandCoordinate1522
