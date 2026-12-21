from pathlib import Path
import numpy as np,sys
f=np.load(sys.argv[1]); g=np.load(sys.argv[2]); i=int(sys.argv[3])
X=f['raw_x'].astype(np.int64);Y=f['raw_y'].astype(np.int64)
P=(X[:,:,None]*Y[:,None,:]).reshape(437,494);L=g['pair_left_inverse'][i].astype(np.int64)
name=f'{i}Part31445'
def pack(a): return hex(sum(int(c)<<(40*j) for j,c in enumerate(a)))
head='namespace RectangularH3.Case3aD8Gale\nopen scoped BigOperators\nset_option maxRecDepth 30000\nset_option maxHeartbeats 4000000\n'
for a,b,x in [(327,382,'A'),(382,437,'B')]:
 s=pack(L[a:b]@P[a:b]); t='k.castLE (by decide)' if x=='A' else 'k.natAdd 55'
 Path(f'D8PairTail{i}{x}1445.lean').write_text(f'''import D8PairData{i}1445
{head}
def tailWord{i}{x}1445 : Nat := {s}
theorem tail_piece{i}{x}1445 :
    (List.ofFn (fun k : Fin 55 => pairTerm{i}1445 (pairPiece{name} ({t})))).sum =
      tailWord{i}{x}1445 := by decide +kernel
#print axioms tail_piece{i}{x}1445
end RectangularH3.Case3aD8Gale
''')
Path(f'D8Pair{name}.lean').write_text(f'''import D8PairAbstractSum1445
import D8PairTail{i}A1445
import D8PairTail{i}B1445
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem add_words : tailWord{i}A1445 + tailWord{i}B1445 = pairWord{name} := by
  decide +kernel
theorem pair_piece{name} :
    (List.ofFn (fun k => pairTerm{i}1445 (pairPiece{name} k))).sum = pairWord{name} :=
  verified_split_terms1445 (m:=55) (n:=55) (fun k => pairTerm{i}1445 (pairPiece{name} k))
    tailWord{i}A1445 tailWord{i}B1445 pairWord{name} tail_piece{i}A1445 tail_piece{i}B1445 add_words
#print axioms pair_piece{name}
end RectangularH3.Case3aD8Gale
''')
