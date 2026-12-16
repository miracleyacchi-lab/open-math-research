import EchoForestForever39
import EchoForestRoute39

/-! Two finite entrance prices, followed by exact width growth,
simultaneous orbits, physical packet joining and the literal grid. -/
namespace RectangularH3.Wide29.Forest39
variable {s j q b c : ℕ}

theorem grid (H : Strict (s+2) b c)
    (hj : 2≤j) (ht : 2*j<s+2) (he : deficit (s+2) b c=j*(b+s)+1)
    (hb : 3*(q+2*j)≤b) (A : Progression s j q) (B : Progression s j (q+1)) :
    GridSpan (s+2) b c (expected (s+2) b c) :=
  unit_grid H hj ht he (by omega : 2≤q+2*j) hb (fun m h _ => every A B m h)

#print axioms grid
end RectangularH3.Wide29.Forest39
