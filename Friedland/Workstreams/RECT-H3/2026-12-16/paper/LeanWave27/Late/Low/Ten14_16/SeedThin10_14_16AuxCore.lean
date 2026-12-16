import SeedThin10_14_16Data
import KernelBool
namespace RectangularH3.QuotientBinary.Thin19
set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
def Q10_14_16_oldAt (i : Nat) : Bool := Binary.checkRange (fun j => oldRow Q10_14_16 10 14 i j 81 59 == 2^(i*14+j)) 14
def Q10_14_16_boundAt (t : Nat) : Bool :=
  Binary.checkRange (fun i => decide (Q10_14_16.u.at (t*10+i) < 2^(1296:Nat))) 10 &&
  Binary.checkRange (fun j => decide (Q10_14_16.v.at (t*14+j) < 2^(1296:Nat))) 14
end RectangularH3.QuotientBinary.Thin19
