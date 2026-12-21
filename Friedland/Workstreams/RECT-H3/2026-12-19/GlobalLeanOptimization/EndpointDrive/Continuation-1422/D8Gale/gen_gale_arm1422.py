from pathlib import Path
import numpy as np, sys
f=np.load(sys.argv[1]); i=int(sys.argv[2]); out=Path(sys.argv[3]); p=1009
X=f['raw_x'].astype(np.int64);Y=f['raw_y'].astype(np.int64)
N=f['pair_basis'].reshape(13,38,57).astype(np.int64)
def pack(a,b): return hex(sum(int(c)<<(j*b) for j,c in enumerate(a)))
for tag, m, xvar, prod in [('X',12,'yn',np.einsum('ijk,j->ik',N,Y[i])[1:]),
                            ('Y',37,'xn',np.einsum('ijk,i->jk',N,X[i])[1:])]:
    words=lambda a,b: '#['+','.join(pack(row,b) for row in a)+']'
    if len(sys.argv)>4 and tag != sys.argv[4]: continue
    start,cnt = map(int,sys.argv[5:7]) if len(sys.argv)>6 else (0,m)
    assert 0 <= start < start+cnt <= m
    suff=f'{start}to{start+cnt}' if (start,cnt)!=(0,m) else ''
    prod=prod[start:start+cnt]
    outer='j' if tag=='X' else 'i'
    word='nWord1422 (armSlot1422 a).succ j' if tag=='X' else 'nWord1422 i (armSlot1422 a).succ'
    col='(finProdFinEquiv ((armSlot1422 a).succ,j))' if tag=='X' else '(finProdFinEquiv (i,(armSlot1422 a).succ))'
    tex='y' if tag=='X' else 'x'
    z= f"""import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin {cnt}) : Fin {m} := ⟨{start}+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := {words(prod%p,10)}
private def qw : Array Nat := {words(prod//p,16)}
def arm{tag}{i}Result{suff}1422 (a : Fin {cnt}) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin {cnt}) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin {cnt}, (∑ {outer}, {xvar} {i} {outer} * {word}) =
      pack pairBase (List.ofFn (arm{tag}{i}Result{suff}1422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_{tag.lower()}{i}_physical{suff}1422 (a : Fin {cnt}) :
    ∀ k, (∑ {outer}, ({tex} {i} {outer} : ZMod 1009) * flatN1422 {col} k) =
      (arm{tag}{i}Result{suff}1422 a k : ZMod 1009) :=
  actual_{tag.lower()}arm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : arm{tag}{i}Result{suff}1422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (rowpack a)
#print axioms arm_{tag.lower()}{i}_physical{suff}1422
end RectangularH3.Case3aD8Gale
"""
    (out/f'D8GaleArm{tag}{i}{suff}1422.lean').write_text(z)
