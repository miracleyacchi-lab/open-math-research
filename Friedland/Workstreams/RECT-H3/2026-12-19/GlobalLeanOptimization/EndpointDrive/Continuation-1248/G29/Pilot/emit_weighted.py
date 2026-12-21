from pathlib import Path
import hashlib, re
q=Path('h3-g29-rehydrate/left32/next552')
data=(q/'row-split/G29Temporal32At552_01LData.lean').read_bytes()
p=Path('h3-g29-rehydrate/next-pivot/G29Small01LeftPolyTapes.lean').read_bytes()
num=lambda k,s:int(re.search(rb'^def '+k+rb' : (?:Nat|\xe2\x84\x95) := (0x[0-9a-f]+)$',s,re.M)[1],16)
A=1<<32
Q=num(b'packedQ',p)
W=num(b'stateTape',data)%(1<<1056)%A**32
weights=[(Q>>((1041-(552+k))*40))%2**40 for k in range(32)]
xs=[W//A**k%A for k in range(32)]
assert max(xs+weights)<=1023
wt=sum(w*A**(31-k) for k,w in enumerate(weights))
val=sum(w*x for w,x in zip(weights,xs))
assert (W*wt)//A**31%A == val
out=Path('h3-publish-1248/G29/Pilot')
(out/'PILOT-INPUT.tsv').write_text(f'state_data_sha\t{hashlib.sha256(data).hexdigest()}\nq_source_sha\t{hashlib.sha256(p).hexdigest()}\nvalue\t{val}\n')
(out/'G29WeightedWindow552_1248.lean').write_text(f'''import G29PhysicalStates552_1248
import G29Small01LeftPolyTapes

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 2048
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
local notation "S" => G29Temporal32At552_01L.getState
private abbrev b : ℕ := 2^32
private def reverseWeights : ℕ := {wt:#x}
theorem weight_readback_1248 : ∀ k : Fin 32, digit b reverseWeights (31-k.val) =
    digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) := by
  decide +kernel
private theorem weighted_window_integer_1248 :
    (∑ k : Fin 32, digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) *
      digit b (S 0) k.val) = digit b ((S 0 % b^32) * reverseWeights) 31 := by
  decide +kernel
theorem weighted_window_physical_1248 :
    (∑ k : Fin 32, (digit (2^40) Small01LeftPolyTapes.packedQ (1041-(552+k.val)) : ZMod 1009) *
      (exactScaled^(552+k.val)).mulVec actualInitial (0 : Fin remain)) =
        (digit b ((S 0 % b^32) * reverseWeights) 31 : ZMod 1009) := by
  have h := congrArg (fun x : ℕ => (x : ZMod 1009)) weighted_window_integer_1248
  push_cast at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  have he := congrFun (physical_states552_1248 k.val (Nat.le_of_lt k.isLt)) (0 : Fin remain)
  rw [← he]

#print axioms weighted_window_physical_1248
end
end RectangularH3.Krylov.TemporalCompact01L
''')
