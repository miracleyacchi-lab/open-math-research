from pathlib import Path
import hashlib, json, sys
data=Path(sys.argv[1]); output=Path(__file__).parent
assert hashlib.sha256(data.read_bytes()).hexdigest()=="e2f58c1e938b15a795bc5737f036551c8b0db2224c78513ae9426c699080da33"
d=json.loads(data.read_text()); Q,L=d["Q"],d["L"]; n=49
def arr(x): return ('#['+','.join(map(arr,x))+']') if isinstance(x,list) else str(x)
def make(m,s): (output/(m+'.lean')).write_text(s.strip()+'\n')
qs=[]; base=2**32
for i,row in enumerate(L):
    t=[sum(a*b for a,b in zip(row,c)) for c in zip(*Q)]
    assert [x%1009 for x in t]==[int(i==j) for j in range(n)]
    qs.append([x//1009 for x in t])
make("D8LQWords1353", """
import D8W0SavedQN1331
namespace RectangularH3.LowDeficit.BAND.D8LQ1353
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
abbrev I := Fin 49
abbrev C := D8W0SavedQN1331.A
private def LL : Array (Array Nat) := @L@
def left (i j : I) : Nat := ((LL[i.val]!)[j.val]!) % 1009
abbrev base : Nat := 2^32
private def WW : Array Nat := @W@
def w (j : I) : Nat := WW[j.val]!
theorem checked_words : ∀ j, pack base (List.ofFn (C j)) = w j := by decide +kernel
theorem raw_fit (i k : I) : (∑ j : I, left i j * C j k) < base := by
  calc
    _ ≤ ∑ _j : I, 1009*1009 := Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
        (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    _ = 49*(1009*1009) := by simp
    _ < base := by decide
#print axioms checked_words
#print axioms raw_fit
end RectangularH3.LowDeficit.BAND.D8LQ1353
""".replace("@L@",arr(L)).replace("@W@",arr([sum(x*base**j for j,x in enumerate(row)) for row in Q])))
for tile in range(7):
    lo=7*tile
    make(f"D8LQTile{tile}1353","""
import D8LQWords1353
namespace RectangularH3.LowDeficit.BAND.D8LQ1353.Tile@t@
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def row (i : Fin 7) : I := ⟨@lo@+i.val, by omega⟩
def r (i : Fin 7) (j : I) : Nat := if row i = j then 1 else 0
private def QQ : Array (Array Nat) := @QQ@
private def q (i : Fin 7) (j : I) : Nat := ((QQ[i.val]!)[j.val]!) % 50000
private theorem check : ∀ i : Fin 7, (∑ j : I, left (row i) j * w j) =
    pack base (List.ofFn (r i)) + 1009*pack base (List.ofFn (q i)) := by decide +kernel
theorem entry_identity (i : Fin 7) (k : I) :
    (∑ j : I, (left (row i) j : ZMod 1009) * (C j k : ZMod 1009)) =
      (if row i = k then 1 else 0) := by
  have h := zmod_matmul_of_exact_packed_rows1312 (B:=base) (p:=1009)
    (by decide) (fun s => left (row s)) C r q w checked_words
    (fun s => raw_fit (row s))
    (by intro s j; unfold r; split <;> decide)
    (by
      intro s j
      have hq : q s j < 50000 := Nat.mod_lt _ (by decide)
      change _ < 4294967296
      unfold r
      split <;> omega)
    check i k
  simpa only [r, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h
#print axioms entry_identity
end RectangularH3.LowDeficit.BAND.D8LQ1353.Tile@t@
""".replace("@t@",str(tile)).replace("@lo@",str(lo)).replace("@QQ@",arr(qs[lo:lo+7])))
lines=['import D8LQTile'+str(i)+'1353' for i in range(7)]
lines+=["namespace RectangularH3.LowDeficit.BAND.D8LQ1353","open scoped BigOperators",
"theorem saved_left_inverse (i k : I) :",
"    (∑ j : I, (left i j : ZMod 1009) * (C j k : ZMod 1009)) = (if i = k then 1 else 0) := by"]
for tile in range(7):
    lo=7*tile
    if tile<6: lines += [f"  by_cases h{tile} : i.val < {lo+7}", "  ·"]
    indent="    " if tile<6 else "  "
    lines += [indent+f"let ii : Fin 7 := ⟨i.val-{lo}, by omega⟩",
              indent+f"have he : Tile{tile}.row ii = i := by",
              indent+"  apply Fin.ext",
              indent+f"  change {lo}+(i.val-{lo}) = i.val",
              indent+"  omega",
              indent+f"simpa only [he] using Tile{tile}.entry_identity ii k"]
lines+=["#print axioms saved_left_inverse","end RectangularH3.LowDeficit.BAND.D8LQ1353"]
make("D8LQComplete1353","\n".join(lines))
