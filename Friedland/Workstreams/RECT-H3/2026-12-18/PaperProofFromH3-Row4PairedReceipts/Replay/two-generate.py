import hashlib, json, struct, sys
from pathlib import Path
cert=json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else 'ExactSeat36Modular.json').read_text())
p=cert['prime']; a=cert['matrix']; n=len(a)
assert p == 65521 and n == 29 and all(len(r) == n for r in a)
assert hashlib.sha256(b''.join(struct.pack('<q', x) for r in a for x in r)).hexdigest() == '653bf359cf858dd53cc5435830df69eb62da896679bc591587ede87f243ee966'
b=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(a)]
for j in range(n):
 k=next(i for i in range(j,n) if b[i][j]); b[j],b[k]=b[k],b[j]
 v=pow(b[j][j],-1,p); b[j]=[x*v%p for x in b[j]]
 for i in range(n):
  if i==j:continue
  v=b[i][j]; b[i]=[(x-v*y)%p for x,y in zip(b[i],b[j])]
inv=[r[n:] for r in b]
assert all(sum(x*y for x,y in zip(a[i],[r[j] for r in inv]))%p==int(i==j) for i in range(n) for j in range(n))
def arr(m):return '#[\n'+',\n'.join('  #['+', '.join(map(str,r))+']' for r in m)+'\n]'
out='''import TwoTicketShared186

namespace RectangularH3.SmallWide.Split187

def exactValues : Array (Array Nat) := VALUES
def inverseValues : Array (Array Nat) := INVERSE

def exactSeat36 : Matrix (Fin 29) (Fin 29) (ZMod 65521) :=
  fun i j => ((exactValues[i.val]!)[j.val]! : ZMod 65521)

def exactSeat36RightInverse : Matrix (Fin 29) (Fin 29) (ZMod 65521) :=
  fun i j => ((inverseValues[i.val]!)[j.val]! : ZMod 65521)

private def dotNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + dotNat n (fun j => f j.succ)

private theorem dotNat_eq_sum (n : Nat) (f : Fin n → Nat) :
    dotNat n f = ∑ i, f i := by
  induction n with
  | zero => simp [dotNat]
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (ih _)

private def checkCell (i j : Fin 29) : Nat :=
  dotNat 29 (fun k => (exactValues[i.val]!)[k.val]! * (inverseValues[k.val]!)[j.val]!) % 65521

private theorem allCells : ∀ i j : Fin 29, checkCell i j = if i = j then 1 else 0 := by
  decide +kernel

theorem exactSeat36_mul_rightInverse : exactSeat36 * exactSeat36RightInverse = 1 := by
  ext i j
  have hh := congrArg (fun n : Nat => (n : ZMod 65521)) (allCells i j)
  simp only [checkCell, dotNat_eq_sum, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul] at hh
  rw [Matrix.mul_apply, Matrix.one_apply]
  change _ = if i = j then 1 else 0
  by_cases h : i = j
  · simpa [h, exactSeat36, exactSeat36RightInverse] using hh
  · simpa [h, exactSeat36, exactSeat36RightInverse] using hh

theorem exactSeat36_mulVec_surjective : Function.Surjective exactSeat36.mulVec :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨exactSeat36RightInverse, exactSeat36_mul_rightInverse⟩

theorem exactSeat36_det_ne_zero : exactSeat36.det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp exactSeat36_mulVec_surjective)).ne_zero

#print axioms exactSeat36_det_ne_zero
end RectangularH3.SmallWide.Split187
'''
Path('TwoTicketRank187.lean').write_text(out.replace('VALUES',arr(a)).replace('INVERSE',arr(inv)))
