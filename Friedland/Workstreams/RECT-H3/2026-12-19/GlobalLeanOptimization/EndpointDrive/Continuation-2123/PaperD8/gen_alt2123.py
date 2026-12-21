import json,numpy as np
from pathlib import Path
o=Path(__file__).resolve().parent
d=json.loads((o/'Linked15GF1009.json').read_text()); Q=np.array(d['quotient'])
H=np.load(o.parents[1]/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')['local_H']
def lit(a): return '#['+','.join(lit(v) if isinstance(v,np.ndarray) else str(v) for v in a)+']'
def inv(A):
 n=len(A); M=np.c_[A.copy(),np.eye(n,dtype=np.int64)]%1009
 for j in range(n):
  i=j+np.flatnonzero(M[j:,j])[0];M[[i,j]]=M[[j,i]]
  M[j]=M[j]*pow(int(M[j,j]),-1,1009)%1009
  w=M[:,j].copy();w[j]=0;M=(M-w[:,None]*M[j])%1009
 return M[:,n:]
header='''namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
'''
s='import D8LinkedShared2123\n\n'+header+'''
def altBeta2123 : Nat := 67108864
def altRep2123 (t : Fin 8) (i : Fin 57) (k : Fin 8) : Nat :=
  hnat (linkedAltPos1920 t) i k

theorem alt_entry_of_pack2123 (t : Fin 8) (i : Fin 9) (k : Fin 8) (r q : Fin 8 → Nat)
    (hr : ∀ k, r k < 1009) (hq : ∀ k, q k < 65536)
    (he : (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 t j)))
      = pack altBeta2123 (List.ofFn r) + 1009 * pack altBeta2123 (List.ofFn q)) :
    (linkedQ2018 * linkedAlt1920 t) i k = (r k : ZMod 1009) := by
  have hb (k : Fin 8) : (∑ j : Fin 57, linkedQNat1920 i j * altRep2123 t j k) < altBeta2123 := by
    calc
      _ ≤ ∑ _j : Fin 57, 1008 * 1008 := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
      _ < altBeta2123 := by decide +kernel
  rw [Matrix.mul_apply]
  exact zmod_product_row_of_exact_pack (p := 1009) (n := 8) (B := altBeta2123)
    (by decide) (linkedQNat1920 i) (altRep2123 t) r q hb hr
    (fun k => by have H := hr k; have H' := hq k; change _ < 67108864; omega) he k

#print axioms alt_entry_of_pack2123
end RectangularH3.D8Arm1552
'''
(o/'D8LinkedAltBase2123.lean').write_text(s)
for t,v in enumerate(d['per_alternative']):
 A=Q@H[v['position']]; P=A%1009
 piv=v['pivot_rows']; V=np.zeros((8,9),dtype=np.int64)
 V[:,piv]=inv(P[piv])
 assert np.array_equal(V@P%1009,np.eye(8,dtype=np.int64))
 assert np.all(np.array(v['annihilator'])@P%1009==0)
 s='import D8LinkedAltBase2123\n\n'+header
 for n,v in [('rTab',P),('qTab',A//1009),('invTab',V)]:
  s+=f'private def {n} : Array (Array Nat) := {lit(v)}\n'
 s+=f'''private def r (i : Fin 9) (k : Fin 8) : Nat := (rTab[i.val]!)[k.val]! % 1009
private def q (i : Fin 9) (k : Fin 8) : Nat := (qTab[i.val]!)[k.val]! % 65536
private def A : Matrix (Fin 9) (Fin 8) LField1920 := fun i k => (r i k : ZMod 1009)
private def V : Matrix (Fin 8) (Fin 9) LField1920 :=
  fun i j => (((invTab[i.val]!)[j.val]! % 1009 : Nat) : ZMod 1009)
private theorem hp (i : Fin 9) :
    (∑ j : Fin 57, linkedQNat1920 i j * pack altBeta2123 (List.ofFn (altRep2123 {t} j))) =
      pack altBeta2123 (List.ofFn (r i)) + 1009 * pack altBeta2123 (List.ofFn (q i)) := by
  fin_cases i <;> decide +kernel

theorem linked_alt{t}_actual2123 : linkedQ2018 * linkedAlt1920 {t} = A := by
  ext i k
  exact alt_entry_of_pack2123 {t} i k (r i) (q i)
    (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

theorem linked_alt{t}_injective2123 :
    Function.Injective (linkedQ2018 * linkedAlt1920 {t}).mulVec := by
  rw [linked_alt{t}_actual2123]
  have key : V*A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide +kernel
  intro x y h
  have h' := congrArg V.mulVec h
  simpa only [Matrix.mulVec_mulVec,key,Matrix.one_mulVec] using h'

theorem linked_alt{t}_annihilate2123 (k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 {t})) {t} k = 0 := by
  rw [linked_alt{t}_actual2123,Matrix.mul_apply]
  fin_cases k <;> decide +kernel

#print axioms linked_alt{t}_actual2123
#print axioms linked_alt{t}_injective2123
#print axioms linked_alt{t}_annihilate2123
end RectangularH3.D8Arm1552
'''
 (o/f'D8LinkedAlt{t}2123.lean').write_text(s)
