from pathlib import Path
import numpy as np
C=Path(__file__).resolve().parent
cert=np.load('h3-publish-1522/Mixed/BAND-large-donor-eliminated.npz')
# Same accepted indexing: mixed row (d,q), ordinary column (t,k).
R=cert["M"][:,4:8].astype(np.int64)
U=cert["I"][4:8,:].astype(np.int64)
s=U@R
T=np.array([[int(i==j) for j in range(4)] for i in range(4)])
assert np.array_equal(s%1009,T)
B=2**27
assert (R>=0).all() and (R<1009).all() and (U>=0).all() and (U<1009).all()
def tape(xs,width):
    return hex(sum(int(x)<<(i*width) for i,x in enumerate(np.ravel(xs))))
def write(n,s): (C/(n+'.lean')).write_text(s)
head='''import BandMixedFoldedData1522
import GaleDonorElimination1522
import PackedMatMul1312

namespace RectangularH3.BandCoordinate.Mixed1522.TrueTile
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
'''
end='\nend RectangularH3.BandCoordinate.Mixed1522.TrueTile\n'
write('BandTrueTileData1552',head+f'''
def rt : Nat := {tape(R,10)}
def ut : Nat := {tape(U,10)}
def qt : Nat := {tape(s//1009,18)}
def wt : Nat := {tape(R,27)}
def col (k : Fin 4) : Ot × Gt := (0, ⟨4+k.val, by omega⟩)
def rr (j : Dt × Qt) (k : Fin 4) : Nat := readWord rt 10 (4*(24*j.1.val+j.2.val)+k.val)
def uu (i : Fin 4) (j : Dt × Qt) : Nat := readWord ut 10 (120*i.val+24*j.1.val+j.2.val)
def ww (j : Dt × Qt) : Nat := readWord wt 108 (24*j.1.val+j.2.val)
def qq (i k : Fin 4) : Nat := readWord qt 18 (4*i.val+k.val)
def target4 (i k : Fin 4) : Nat := if i.val = k.val then 1 else 0
'''+end)
# One-time comparison with the actual physical L,H,π,η, independent of U.
topen='''\nnamespace RectangularH3.BandCoordinate.Mixed1522.TrueTile
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
'''
for d in range(5):
    write(f'BandTrueTileRead{d}1552','import BandTrueTileData1552\n'+topen+f'''
theorem read{d} : ∀ (q : Qt) (k : Fin 4),
    (rr ({d},q) k : ZMod 1009) = donorReduced1522 L H pi eta ({d},q) (col k) := by
  decide +kernel
#print axioms read{d}
'''+end)
write('BandTrueTileArithmetic1552','import BandTrueTileData1552\n'+topen+'''
private theorem rrb : ∀ j k, rr j k < 1009 := by decide +kernel
private theorem uub : ∀ i j, uu i j < 1009 := by decide +kernel
theorem arithmetic4 : ∀ (i k : Fin 4),
    (∑ j : Dt × Qt, (uu i j : ZMod 1009) * (rr j k : ZMod 1009)) =
      ((target4 i k : Nat) : ZMod 1009) := by
  refine zmod_matmul_of_exact_packed_rows1312 (B := 2^27) (p := 1009)
    (by decide) uu rr target4 qq ww ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · intro i k
    calc
      _ ≤ ∑ _ : Dt × Qt, 1008*1008 := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul (by have := uub i j; omega) (by have := rrb j k; omega)
      _ < 2^27 := by decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms arithmetic4
'''+end)
write('BandTrueTileActual1552','import BandTrueTileArithmetic1552\n'+
    ''.join(f'import BandTrueTileRead{d}1552\n' for d in range(5))+topen+'''
theorem actual_BAND_left_inverse_tile1552 (i k : Fin 4) :
    (∑ j : Dt × Qt, (uu i j : ZMod 1009) *
      donorReduced1522 L H pi eta j (col k)) = (target4 i k : ZMod 1009) := by
  have hr (j : Dt × Qt) : donorReduced1522 L H pi eta j (col k) = (rr j k : ZMod 1009) := by
    rcases j with ⟨d,q⟩
    fin_cases d
    · exact (read0 q k).symm
    · exact (read1 q k).symm
    · exact (read2 q k).symm
    · exact (read3 q k).symm
    · exact (read4 q k).symm
  simp_rw [hr]
  exact arithmetic4 i k
#print axioms actual_BAND_left_inverse_tile1552
'''+end)
