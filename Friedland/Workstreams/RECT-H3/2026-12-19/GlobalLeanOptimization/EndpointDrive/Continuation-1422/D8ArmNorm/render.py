import pathlib,sys,hashlib,numpy as np
b=pathlib.Path(sys.argv[1]); p=pathlib.Path(__file__).parent
f=b/'gale-nested-chart-cert.npz'; assert hashlib.sha256(f.read_bytes()).hexdigest()=='5542f4f47b73a1a3bf36081918cdc5c18ac40f15474c6cf514a5e0998cdd6402'
d=np.load(f); A=np.concatenate((d['c0_pivot'],d['c0_free_matrix']),axis=1).astype(np.int64); U=d['c0_left_inverse'].astype(np.int64)
assert list(d['c0_cols'])==list(range(49)) and list(d['c0_free'])==list(range(49,57))
P=U@A; assert np.array_equal(P[:,:49]%1009,np.eye(49,dtype=np.int64))
def pack(z,w): return hex(sum(int(x)<<(w*i) for i,x in enumerate(z)))
def arr(x): return '#['+','.join(x)+']'
ns='RectangularH3.Case3aD8Gale.MarkNorm3751422'
common='''import D8GaleArmFull3751422
import D8SharedHData1422
import PackedMatMul1312
namespace @NS@
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
abbrev beta : Nat := 2^26
abbrev I := Fin 49
abbrev J := Fin 57
def markRow (i : I) : Fin 12 ⊕ Fin 37 := finSumFinEquiv.symm i
def c (i : I) (j : J) : Nat :=
  (Sum.elim (fun e => mark375XData1422 e j) (fun e => mark375YData1422 e j) (markRow i)) % 1009
private def wds : Array Nat := @W@
def word (i : I) : Nat := wds[i.val]!
private def lds : Array Nat := @L@
def left (i k : I) : Nat := ((lds[i.val]! >>> (10*k.val)) % 1024) % 1009
def res (i : I) (j : J) : Nat :=
  if h : j.val < 49 then if i.val=j.val then 1 else 0
  else (1009-sharedHnat1422 (.inl 0) (Fin.castLE (by decide : 49 ≤ 57) i)
    ⟨j.val-49,by omega⟩)%1009
theorem c_physical (i : I) (j : J) :
    (c i j : ZMod 1009) = mark375Physical1422 (markRow i) j := by
  rw [←mark375_storage_eq_physical1422]
  change (_ % 1009 : Nat) |>.cast = _
  rw [ZMod.natCast_mod]
  cases hh : markRow i <;> rfl
theorem words_read : ∀ j : I, pack beta (List.ofFn (c j)) = word j := by decide +kernel
theorem raw_fit (i : I) (k : J) : (∑ j : I, left i j * c j k) < beta := by
  calc
    _ ≤ ∑ _j : I, 1009*1009 := Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    _ = 49*(1009*1009) := by simp
    _ < beta := by decide
theorem res_bound (i : I) (k : J) : res i k < 1009 := by
  unfold res
  split
  · split <;> decide
  · exact Nat.mod_lt _ (by decide)
#print axioms c_physical
#print axioms words_read
end @NS@
'''
common=common.replace('  change (_ % 1009 : Nat) |>.cast = _\n  rw [ZMod.natCast_mod]\n  cases hh : markRow i <;> rfl','  unfold c\n  rw [ZMod.natCast_mod]\n  cases hh : markRow i <;> rfl')
(p/'D8MarkNormWords1422.lean').write_text(common.replace('@NS@',ns).replace('@W@',arr([pack(a,26) for a in A])).replace('@L@',arr([pack(a,10) for a in U])))
for t in range(7):
 s='''import D8MarkNormWords1422
namespace @NS@.Tile@T@
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨@LO@+j.val, by omega⟩
private def qds : Array Nat := @Q@
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark375Physical1422 (markRow j) k) =
      (res (row i) k : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => left (row i)) c (fun i => res (row i)) q word words_read
    (fun i => raw_fit (row i))
    (fun i => res_bound (row i))
    (by
      intro i j
      have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) j
      change _ < 67108864
      omega)
    checked i k
  simpa only [c_physical] using e
#print axioms normalized
end @NS@.Tile@T@
'''
 (p/f'D8MarkNormTile{t}1422.lean').write_text(s.replace('@NS@',ns).replace('@T@',str(t)).replace('@LO@',str(7*t)).replace('@Q@',arr([pack(x//1009,16) for x in P[7*t:7*(t+1)]])))
