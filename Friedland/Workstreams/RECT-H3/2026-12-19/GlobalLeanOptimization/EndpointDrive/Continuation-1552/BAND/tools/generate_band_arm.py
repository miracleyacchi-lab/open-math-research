"""Generate sparse physical-arm packed receipts from the pinned BAND witness."""
from pathlib import Path
from hashlib import sha256
import numpy as np
import sys
p=Path(__file__).resolve().parent.parent
fn=p.parent.parent/'h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz'
assert sha256(fn.read_bytes()).hexdigest()=='818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd'
z=np.load(fn,allow_pickle=False)
X,Y,W,N,arm,H=(z[k].astype(np.int64) for k in ('mark_x','mark_y','W','pair_N','arms','local_H'))
def vec(v):return '#['+','.join(str(int(k)) for k in v)+']'
def mat(m):return '#['+','.join(vec(v) for v in m)+']'
def words(a,w):return '#['+','.join(hex(sum(int(q)<<(w*i) for i,q in enumerate(row))) for row in a)+']'
mark=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); assert 0<=mark<17 and 0<=lo<hi<=24
weights=np.array([[Y[mark,j] if i==a else 0 for i,j in W] for a in range(1,13)] +
                 [[X[mark,i] if j==b else 0 for i,j in W] for b in range(1,13)],dtype=np.int64)
M=weights@N
assert np.array_equal(M%1009,arm[mark]) and np.max(M//1009)<65536
common='''import BandCoordinatePairData1458
import PackedMatMul1312
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
abbrev beta := 67108864
abbrev AIndex := Fin 12 ⊕ Fin 12
def armRow (i : Fin 24) : Fin 13 ⊕ Fin 13 :=
  (finSumFinEquiv.symm i : AIndex).elim (fun a => .inl a.succ) (fun b => .inr b.succ)
def wt (s : Fin 17) (i : Fin 24) (w : Fin 51) : Nat :=
  (armRow i).elim
    (fun a => if (cell w).2 = a then y s (cell w).1 else 0)
    (fun b => if (cell w).1 = b then x s (cell w).2 else 0)
private theorem xbound : ∀ (i : Fin 17) (j : Fin 13), x i j ≤ 1023 := by decide +kernel
private theorem ybound : ∀ (i : Fin 17) (j : Fin 13), y i j ≤ 1023 := by decide +kernel
theorem wt_bound (s : Fin 17) (i : Fin 24) (w : Fin 51) : wt s i w ≤ 1023 := by
  unfold wt
  cases armRow i with
  | inl a => simp only [Sum.elim_inl]; split <;> first | exact ybound _ _ | decide
  | inr b => simp only [Sum.elim_inr]; split <;> first | exact xbound _ _ | decide
theorem nn_bound (w : Fin 51) (k : Fin 34) : nn w k ≤ 1023 := by
  have h : nn w k < 1009 := Nat.mod_lt _ (by decide)
  omega
theorem raw_fit (s : Fin 17) (i : Fin 24) (k : Fin 34) :
    (∑ w : Fin 51, wt s i w * nn w k) < beta := by
  calc
    _ ≤ ∑ _w : Fin 51, 1023 * 1023 := by
      apply Finset.sum_le_sum
      intro w _
      exact Nat.mul_le_mul (wt_bound s i w) (nn_bound w k)
    _ < beta := by decide +kernel

end RectangularH3.BandCoordinate1522
'''
(p/'BandArmRead1522.lean').write_text(common)
for u,v in ((0,17),(17,34),(34,51)):
    s=f'''import BandArmRead1522
namespace RectangularH3.BandCoordinate1522.Tile{u}
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def idx (i : Fin {v-u}) : Fin 51 := ⟨{u}+i.val, by omega⟩
def data : Array Nat := {words(N[u:v],26)}
def word (i : Fin {v-u}) : Nat := data[i.val]!
theorem read : ∀ (i : Fin {v-u}), pack beta (List.ofFn (nn (idx i))) = word i := by
  decide +kernel
#print axioms read
end RectangularH3.BandCoordinate1522.Tile{u}
'''
    (p/f'BandArmNWords{u}1522.lean').write_text(s)
s='''import BandArmNWords01522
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
'''
(p/'BandArmNWords1522.lean').write_text(s)
s=f'''import BandArmNWords1522
namespace RectangularH3.BandCoordinate1522
open RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
namespace M{mark}R{lo}
def row (i : Fin {hi-lo}) : Fin 24 := ⟨{lo}+i.val, by omega⟩
private def resData : Array Nat := {words(M[lo:hi]%1009,10)}
private def quoData : Array Nat := {words(M[lo:hi]//1009,16)}
def res (i : Fin {hi-lo}) (k : Fin 34) : Nat := (resData[i.val]! >>> (10*k.val)) % 1024
def quo (i : Fin {hi-lo}) (k : Fin 34) : Nat := (quoData[i.val]! >>> (16*k.val)) % 65536
private theorem res_fit : ∀ i k, res i k < 1009 := by decide +kernel
private theorem packed : ∀ i, (∑ w : Fin 51, wt {mark} (row i) w * word w) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (quo i)) := by decide +kernel
theorem exact_arm (i : Fin {hi-lo}) (k : Fin 34) :
    (∑ w : Fin 51, (wt {mark} (row i) w : ZMod 1009) * (nn w k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => wt {mark} (row i)) nn res quo word words_read
    (fun i => raw_fit {mark} (row i)) res_fit
    (by
      intro i k
      have hq : quo i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_fit i k
      change _ < 67108864
      omega)
    packed i k
#print axioms exact_arm
end M{mark}R{lo}
end RectangularH3.BandCoordinate1522
'''
(p/f'BandArmMark{mark}Rows{lo}to{hi}1522.lean').write_text(s)
