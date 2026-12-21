"""Bind packed D8 pair data to the independently reconstructed archive.
This generator itself is not a Lean receipt. Its first-row identity is later
consumed by the existing exact packed product theorem, at the real marks.
"""
from pathlib import Path
from hashlib import sha256
from sys import argv
import numpy as np
P=1009
B=2**32
trace=Path(argv[1]).read_bytes()
assert sha256(trace).hexdigest()=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
ev={}
for line in trace.splitlines():
    w=line.split()
    if w[:1]==[b'kernel'] and ev: break
    if w[:1]==[b'mat']:
        key=w[1].decode(); r,c=map(int,w[2:4])
        ev[key]=np.asarray(w[4:],dtype=np.int64).reshape(r,c)
A,N=ev['input'],ev['basis']
assert A.shape==(437,494) and N.shape==(494,57)
assert np.array_equal(N[437:,:],np.eye(57,dtype=np.int64))
raw=N.astype('<u2').tobytes(order='C')
assert sha256(raw).hexdigest()==argv[2]
s=1
T=[]
for _ in range(49):
    s=s*48271%2147483647
    T.append(s%1009)
X,Y=[1]+T[:12],[1]+T[12:]
assert np.array_equal(A[0],(np.array(X)[:,None]*np.array(Y)[None,:]).reshape(-1)%1009)
S=A[0]@N
assert not np.any(S%1009)
def mk(n,seq):
    return sum(int(k)*n**i for i,k in enumerate(seq))
assert max(S)<B
q=S//1009
assert mk(B,S)==1009*mk(B,q)
text='''import BandD8Physical1104
import G29PackedProductRow

namespace RectangularH3.LowDeficit.BAND.D8Pair1139

open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev D8 := case3aD8Input1104

/-- All 437 pivot rows of the attached D8 pair-kernel basis, packed little
endian in base 1024. The 57 free rows are a literal identity, not a table
looked up by a default value. -/
private def pivotWords : Array Nat := #[
  {{WORDS}}
]

private theorem pivotWords_size : pivotWords.size = 437 := by decide +kernel

private def pivotWord (i : Fin 437) : Nat :=
  pivotWords[i.val]'(pivotWords_size ▸ i.isLt)

private def pairDigit (k : Fin 494) (j : Fin 57) : Nat :=
  if hk : k.val < 437 then (pivotWord ⟨k.val,hk⟩ / 1024^j.val) % 1024
  else if k.val = 437+j.val then 1 else 0

private theorem pairDigit_lt (k : Fin 494) (j : Fin 57) : pairDigit k j < 1024 := by
  unfold pairDigit
  split
  · exact Nat.mod_lt _ (by decide)
  · split <;> decide

private abbrev flat : (Fin 13 × Fin 38) ≃ Fin 494 := finProdFinEquiv

/-- A single fixed candidate N used by all the subsequent physical slice
and window checks. No claim of completeness without the actual pivots. -/
def pairBasis : Matrix (Fin 13 × Fin 38) (Fin 57) (ZMod 1009) :=
  fun q j => (pairDigit (flat q) j : ZMod 1009)

theorem pairBasis_free (i j : Fin 57) :
    pairBasis (flat.symm ⟨437+i.val,by have := i.isLt; omega⟩) j =
      if i=j then 1 else 0 := by
  unfold pairBasis
  rw [Equiv.apply_symm_apply]
  have hi : ¬ (437+i.val < 437) := by omega
  simp only [pairDigit, Fin.val_mk, dif_neg hi, Nat.add_left_cancel_iff]
  by_cases he : i = j
  · subst j; simp
  · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp [he,hv]

private def row0X (i : Fin 13) : Nat :=
  (#[{{X}}] : Array Nat)[i.val]'(by exact i.isLt)
private def row0Y (i : Fin 38) : Nat :=
  (#[{{Y}}] : Array Nat)[i.val]'(by exact i.isLt)

private theorem row0X_eq : ∀ i, D8.coordX 0 i = (row0X i : ZMod 1009) := by
  decide +kernel
private theorem row0Y_eq : ∀ i, D8.coordY 0 i = (row0Y i : ZMod 1009) := by
  decide +kernel

private def l (k : Fin 494) : Nat :=
  let q := flat.symm k
  row0X q.1 * row0Y q.2 % 1009

private def q (j : Fin 57) : Nat :=
  (#[{{Q}}] : Array Nat)[j.val]'(by exact j.isLt)

private theorem q_fit : ∀ j, (0 : Nat) + 1009 * q j < 2^32 := by
  decide +kernel

private theorem packed_eq :
    (∑ k : Fin 494, l k * pack (2^32) (List.ofFn (pairDigit k))) =
    pack (2^32) (List.ofFn (fun _ : Fin 57 => 0)) + 1009 * pack (2^32) (List.ofFn q) := by
  decide +kernel

/-- All 57 annihilation coefficients for the FIRST actual physical pair
row, from one carry-free identity. Other rows and actual pivot rank remain
separate proof obligations. -/
theorem pairBasis_actual_AN_row0 (j : Fin 57) :
    ((pairMatrix D8.coordX D8.coordY) * pairBasis) 0 j = 0 := by
  have hRaw (k : Fin 57) : (∑ i : Fin 494, l i * pairDigit i k) < 2^32 := by
    calc
      _ ≤ ∑ _i : Fin 494, 1009*1024 := by
        exact Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (Nat.le_of_lt (pairDigit_lt i k))
      _ = 494*(1009*1024) := by simp
      _ < 2^32 := by decide
  have hh := zmod_product_row_of_exact_pack (B:=2^32) (p:=1009) (by decide)
    l pairDigit (fun _ : Fin 57 => 0) q hRaw (fun _ => by decide) q_fit packed_eq j
  rw [Matrix.mul_apply, ← flat.symm.sum_comp]
  simp only [pairMatrix, row0X_eq, row0Y_eq, pairBasis, Equiv.apply_symm_apply]
  simpa only [l, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_zero] using hh

#print axioms pairBasis_free
#print axioms pairBasis_actual_AN_row0
end RectangularH3.LowDeficit.BAND.D8Pair1139
'''
for k,v in {'WORDS':',\n  '.join(hex(mk(1024,r)) for r in N[:437]),
            'X':','.join(map(str,X)), 'Y':','.join(map(str,Y)),
            'Q':','.join(map(str,q))}.items():
    text=text.replace('{{'+k+'}}',v)
Path(argv[3]).write_text(text)
