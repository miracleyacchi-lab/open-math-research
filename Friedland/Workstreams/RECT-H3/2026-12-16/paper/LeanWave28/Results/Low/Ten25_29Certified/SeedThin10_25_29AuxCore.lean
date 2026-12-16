import SeedThin10_25_29Data
import KernelBool
namespace RectangularH3.QuotientBinary.Thin19
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
def Q10_25_29_oldAt (i : Nat) : Bool := Binary.checkRange (fun j => oldRow Q10_25_29 10 25 i j 133 117 == 2^(i*25+j)) 25
def Q10_25_29_boundAt (t : Nat) : Bool :=
  Binary.checkRange (fun i => decide (Q10_25_29.u.at (t*10+i) < 2^(3857:Nat))) 10 &&
  Binary.checkRange (fun j => decide (Q10_25_29.v.at (t*25+j) < 2^(3857:Nat))) 25
end RectangularH3.QuotientBinary.Thin19
