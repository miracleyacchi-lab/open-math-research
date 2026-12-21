"""Emit finite physical pivot readback receipts without recomputing actual rows.

The checked target for every strip is the already accepted BandPairPilotRowR,
not the reconstructable output of the numerical PLU oracle. All quotient
certificates are replayed by the independent Lean kernel, if they pass.
"""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

root, cpath, outdir = map(Path,sys.argv[1:4])
ri, loc, width = map(int,sys.argv[4:7])
raw = cpath.read_bytes()
assert sha256(raw).hexdigest() == "6e749a58c46b0a9194bce24ce24f837606af9d0f9e1b3079a7b6af1ab0c60abb"
record = json.loads(raw)
n = record['dimension']
assert 0 <= ri < n and 0 <= loc < loc + width <= n
assert record['field'] == 1009 and record['permutation'] == list(range(n))
lo, up = iter(record['lower_left_row_major']), iter(record['upper_row_major'])
L = [[next(lo) if j<i else (1 if j==i else 0) for j in range(n)] for i in range(n)]
U = [[next(up) if j>=i else 0 for j in range(n)] for i in range(n)]
pin = record['source_rows'][ri]
rdata = (root / pin['source']).read_bytes()
assert sha256(rdata).hexdigest() == pin['source_sha256']
assert sha256((root / f'h3-band-rehydrate/obj/BandPairPilotRow{ri}.olean').read_bytes()).hexdigest() == pin['olean_sha256']
line = re.search(rb'def pairPilotRow'+str(ri).encode()+rb'\s*:\s*Array Nat\s*:=\s*#\[([0-9,\s]+)\]',rdata)
row = list(map(int,line[1].split(b',')))
assert len(row)==169 and all(0<=x<1009 for x in row)
q = []
for j in range(loc,loc+width):
    u = sum(L[ri][k]*U[k][j] for k in range(n))
    assert u % 1009 == row[j]
    q.append(u//1009)
quotients = '#[' + ', '.join(map(str,q)) + ']'
tag = f'{ri}From{loc}Width{width}'; module = f'BandPilotPLURow{tag}1200'
dest = outdir/f'{module}.lean'
dest.write_text(f"""import BandPilotTriangularFactors1200
import BandPackedRowReceipt1104
import BandPairPivotWordReadback1104
import BandPairPilotRow{ri}

namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators

set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

private def cols : Fin {width} → Fin 135 := fun j => ⟨{loc}+j.val, by omega⟩
private def q : Fin {width} → Nat := fun j => ({quotients} : Array Nat).getD j.val 0
private def r : Fin {width} → ZMod 1009 :=
  fun j => (pairPilotRow{ri}.getD (cols j).val 0 : ZMod 1009)
private abbrev B : Nat := 2^28

theorem pilot_plu_row{tag}_1200 (j : Fin {width}) :
    (pairPivotLower1200 * pairPivotUpper1200) {ri} (cols j) =
      pairActualPivot1015 {ri} (cols j) := by
  rw [pair_actual_pivot_word_1104 {ri} pairPilotRow{ri} literal_pair_pilot_row{ri}]
  exact band_row_of_exact_pack_1104 (B := B) (by decide) (by decide)
    pairPivotLower1200 pairPivotUpper1200 {ri} cols r q
    (by decide +kernel) (by decide +kernel) j

#print axioms pilot_plu_row{tag}_1200
end RectangularH3.LowDeficit.BAND
""",encoding='utf8')
print(dest)
