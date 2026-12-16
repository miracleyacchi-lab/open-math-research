import SeedThin11_13_15Data
import KernelBool
namespace RectangularH3.QuotientBinary.Thin19
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
def Q11_13_15_oldAt (i : Nat) : Bool := Binary.checkRange (fun j => oldRow Q11_13_15 11 13 i j 85 58 == 2^(i*13+j)) 13
def Q11_13_15_boundAt (t : Nat) : Bool :=
  Binary.checkRange (fun i => decide (Q11_13_15.u.at (t*11+i) < 2^(1275:Nat))) 11 &&
  Binary.checkRange (fun j => decide (Q11_13_15.v.at (t*13+j) < 2^(1275:Nat))) 13
end RectangularH3.QuotientBinary.Thin19
