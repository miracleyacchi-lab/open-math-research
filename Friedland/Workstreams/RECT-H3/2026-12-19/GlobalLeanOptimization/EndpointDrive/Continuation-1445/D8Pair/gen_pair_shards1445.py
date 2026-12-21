from pathlib import Path
import numpy as np,sys
f=np.load(sys.argv[1]); g=np.load(sys.argv[2]); i=int(sys.argv[3])
X=f['raw_x'].astype(np.int64); Y=f['raw_y'].astype(np.int64)
P=(X[:,:,None]*Y[:,None,:]).reshape(437,494); L=g['pair_left_inverse'][i].astype(np.int64)
R=L@P
assert np.array_equal(g['pair_cols'], np.arange(437))
assert np.array_equal(g['pair_free'], np.arange(437,494))
assert np.array_equal(R[:437]%1009, np.arange(437)==i)
assert np.array_equal(R[437:]%1009, (-f['pair_basis'][i,:].astype(np.int64))%1009)
pack=lambda w,b: hex(sum(int(c)<<(b*j) for j,c in enumerate(w)))
B=[0,109,218,327,437]
header='namespace RectangularH3.Case3aD8Gale\nopen scoped BigOperators\nopen RectangularH3.Packet.G29Packed\nset_option maxRecDepth 30000\nset_option maxHeartbeats 4000000\n'
suffix=lambda j:f'{i}Part{j}1445'
data=f'''import D8GalePairFast1422
{header}
private def lw : Nat := {pack(L,10)}
private def rw' : Nat := {pack(R%1009,10)}
private def qw : Nat := {pack(R//1009,30)}
def pairInv{i}1445 (j : Fin 437) : Nat := (lw >>> (10*j.val)) % 1024 % 1009
def pairRes{i}1445 (k : Fin (13*38)) : Nat := (rw' >>> (10*k.val)) % 1024 % 1009
def pairQ{i}1445 (k : Fin (13*38)) : Nat := (qw >>> (30*k.val)) % 1073741824
def pairTerm{i}1445 (j : Fin 437) := pairInv{i}1445 j * (fastX1422 j * fastY1422 j)
'''
for j,(a,b) in enumerate(zip(B,B[1:])):
 n=b-a; s=suffix(j)
 v=pack(L[a:b]@P[a:b],40)
 piece=['k.castLE (by decide)', '(k.castLE (show 109 ≤ 328 by decide)).natAdd 109',
  '((k.castLE (show 109 ≤ 219 by decide)).natAdd 109).natAdd 109','((k.natAdd 109).natAdd 109).natAdd 109'][j]
 data+=f'''def pairPiece{s} (k : Fin {n}) : Fin 437 := {piece}
def pairWord{s} : Nat := {v}
'''
 Path(f'D8Pair{s}.lean').write_text(f'''import D8PairData{i}1445
{header}
theorem pair_piece{s} :
    (List.ofFn (fun k => pairTerm{i}1445 (pairPiece{s} k))).sum = pairWord{s} := by
  decide +kernel
#print axioms pair_piece{s}
end RectangularH3.Case3aD8Gale
''')
Path(f'D8PairData{i}1445.lean').write_text(data+'end RectangularH3.Case3aD8Gale\n')
Path(f'D8PairRow{i}1445.lean').write_text(f'''import D8PairAbstractSum1445
import D8Pair{i}Part01445
import D8Pair{i}Part11445
import D8Pair{i}Part21445
import D8Pair{i}Part31445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
 
private theorem words_to_pack :
    pairWord{i}Part01445 + (pairWord{i}Part11445 + (pairWord{i}Part21445 + pairWord{i}Part31445)) =
      pack pairBase (List.ofFn pairRes{i}1445) + 1009 * pack pairBase (List.ofFn pairQ{i}1445) := by
  decide +kernel

private theorem rowpack :
    (∑ j, pairInv{i}1445 j * (xword j * yword j)) =
      pack pairBase (List.ofFn pairRes{i}1445) + 1009 * pack pairBase (List.ofFn pairQ{i}1445) :=
  (fastPair_read1422 pairInv{i}1445).symm.trans
    (verified_four_terms1445 (pairTerm{i}1445) pairWord{i}Part01445 pairWord{i}Part11445
      pairWord{i}Part21445 pairWord{i}Part31445 _
      pair_piece{i}Part01445 pair_piece{i}Part11445 pair_piece{i}Part21445 pair_piece{i}Part31445 words_to_pack)
theorem pair_row_{i}_physical1445 :
    ∀ k, (∑ j, (pairInv{i}1445 j : ZMod 1009) * (PN j k : ZMod 1009)) =
      (pairRes{i}1445 k : ZMod 1009) :=
  physical_pair_row1422 _ _ _ (fun _ => Nat.mod_lt _ (by decide)) (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : pairRes{i}1445 k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : pairQ{i}1445 k < 1073741824 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) rowpack
#print axioms pair_row_{i}_physical1445
end RectangularH3.Case3aD8Gale
''')
Path(f'D8PairRow{i}Normalized1445.lean').write_text(f'''import D8PairRow{i}1445
import D8GalePairBasis1422
import Mathlib.Data.Matrix.Basic
namespace RectangularH3.Case3aD8Gale
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem residues_normalized (p : Fin 437 ⊕ Fin 57) :
    (pairRes{i}1445 ((@finSumFinEquiv 437 57) p) : ZMod 1009) =
      p.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) {i} q)
        (fun f => -Ntop1422 {i} f) := by
  cases p
  · exact (show ∀ q : Fin 437, (pairRes{i}1445 ((@finSumFinEquiv 437 57) (.inl q)) : ZMod 1009) =
      (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) {i} q by decide +kernel) _
  · exact (show ∀ f : Fin 57, (pairRes{i}1445 ((@finSumFinEquiv 437 57) (.inr f)) : ZMod 1009) =
      -Ntop1422 {i} f by decide +kernel) _

theorem pair_row{i}_normalized1445 (p : Fin 437 ⊕ Fin 57) :
    (∑ t, (pairInv{i}1445 t : ZMod 1009) * (PN t ((@finSumFinEquiv 437 57) p) : ZMod 1009)) =
      p.elim (fun q => (1 : Matrix (Fin 437) (Fin 437) (ZMod 1009)) {i} q)
        (fun f => -Ntop1422 {i} f) :=
  (pair_row_{i}_physical1445 ((@finSumFinEquiv 437 57) p)).trans (residues_normalized p)
#print axioms pair_row{i}_normalized1445
end RectangularH3.Case3aD8Gale
''')
