import Init.Data.Nat.Bitwise

namespace RectangularH3.G29OneTarget

/-- Literal list of original triples from a nonnegative integer tape.
Three 5-bit coordinate slots per entry; low entry first. -/
def decodeFillerTape1741 : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n+1, tape =>
    (tape % 32, (tape >>> 5) % 32, (tape >>> 10) % 32) ::
      decodeFillerTape1741 n (tape >>> 15)

theorem decodeFillerTape1741_example :
    decodeFillerTape1741 3 (0 + (1+2*32+3*1024)*32768 + (24+25*32+26*1024)*1073741824)
      = [(0,0,0),(1,2,3),(24,25,26)] := rfl

#print axioms decodeFillerTape1741_example
end RectangularH3.G29OneTarget
