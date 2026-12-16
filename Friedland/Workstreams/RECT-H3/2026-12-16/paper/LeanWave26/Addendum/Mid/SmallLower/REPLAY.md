# Wave26: full smallLower branch

The terminal theorem MidLowerResult / RectangularH3.Packet.Lower26.smallLower
has exactly the strict smallLower field type. The stronger lower_grid
constructs the integer-grid statement with the original critical rank.

For fixed a, the width index j has 0 ≤ j < 65−a; b = a+j.
For fixed a,b, the third index i has 0 ≤ i < a+b−12;
c = a+b+3+i ranges from L+5 to 2L−6 inclusive. These two finite
indexings are proved exhaustive by family_grid and row_grid, not inferred
from a Python count. Each of the 558 width intervals is kernel checked
separately and reassembled using the recursive Boolean conjunction.

MidLowerDecode uses one of four acceptance tests:
* A nonzero Rotor entry with the separate original row certificate.
* A spare-slice inequality in either orientation or an actual matching.
* A ticket into one of 46 certified older lists, rechecking all three
  coordinates at that index. Missing entries fail.
* An exact match with a named packet or the 200-key Path.prior_covered
  theorem.

MidLowerSparse proves that each test implies GridSpan on the same triple;
it does not assume a coverage statement. Every lookup has an explicit
membership proof, and the accepted sparse entry is passed to the original
row theorem. No interpolation between numerical endpoints is used.

Build in ORDER using Lean 4.33.1 and mathlib
0df444a360eaa60ab8c11dca51a86af692955474 with all earlier flat sources
and compiled objects on LEAN_PATH, including Wave26 Path.
    lean -j1 -M3500 -DwarningAsError=true --root=. -o NAME.olean NAME.lean
Arithmetic rows were checked individually at -M1740, decode at -M1530.
Use LEAN_NUM_THREADS=1 leanchecker -v NAME for separate replay.
INPUT_SHA256 records direct external sources and objects; it does not
certify every earlier module independently. Run python3 audit.py with
LEAN_PATH set to flat source roots to reproduce audit.log. The diagnostic
counts use the first applicable route and are not needed by any proof.
