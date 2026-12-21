from pathlib import Path
import numpy as np
import sys
cert, creds, out = map(Path,sys.argv[1:4]); i=int(sys.argv[4]); p=1009; bits=40
f=np.load(cert); g=np.load(creds)
x=f['raw_x'].astype(np.int64); y=f['raw_y'].astype(np.int64)
P=(x[:,:,None]*y[:,None,:]).reshape(437,494)
l=g['pair_left_inverse'][i].astype(np.int64); r=l@P
R=r%p; Q=r//p
assert all(R[g['pair_cols']]==(np.arange(437)==i))
assert all(R[g['pair_free']]==(-f['pair_basis'][g['pair_cols'][i],:].astype(np.int64))%p)
def pack(A,bits): return hex(sum(int(c)<<(bits*j) for j,c in enumerate(A)))
t=f"""import D8GalePairFast1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def lw : Nat := {pack(l,10)}
private def rw' : Nat := {pack(R,10)}
private def qw : Nat := {pack(Q,30)}
def pairInvRow{i}1422 (j : Fin 437) : Nat := (lw >>> (10*j.val)) % 1024 % 1009
def pairResRow{i}1422 (k : Fin (13*38)) : Nat := (rw' >>> (10*k.val)) % 1024 % 1009
private def q (k : Fin (13*38)) : Nat := (qw >>> (30*k.val)) % 1073741824

private theorem rowpack :
    (∑ j, pairInvRow{i}1422 j * (xword j * yword j)) =
      pack pairBase (List.ofFn pairResRow{i}1422) + 1009 * pack pairBase (List.ofFn q) := by
  rw [← fastPair_read1422]
  decide +kernel

theorem pair_row_{i}_physical1422 :
    ∀ k, (∑ j, (pairInvRow{i}1422 j : ZMod 1009) * (PN j k : ZMod 1009)) =
      (pairResRow{i}1422 k : ZMod 1009) :=
  physical_pair_row1422 _ _ _ (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : pairResRow{i}1422 k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q k < 1073741824 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) rowpack
#print axioms pair_row_{i}_physical1422
end RectangularH3.Case3aD8Gale
"""
out.write_text(t)
