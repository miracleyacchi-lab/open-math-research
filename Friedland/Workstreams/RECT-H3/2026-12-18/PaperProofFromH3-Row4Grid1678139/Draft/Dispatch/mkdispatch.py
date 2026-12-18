#!/usr/bin/env python3
"""Generate only dispatch data from the exact pinned residual catalog."""
import json, sys
from pathlib import Path
p=Path(sys.argv[1])
rows=[json.loads(l)['format'] for l in p.read_text().splitlines()]
keys=[tuple(x[:3]) for x in rows]
assert len(keys)==len(set(keys))==102
assert all(r==(a*b*c+a+b+c-3)//(a+b+c-2) for a,b,c,r in rows)
assert all(13<=a<=24 and 65<=b<=599 and a+b+3<=c and c+6<=2*(a+b-2)
           and b<c<(a-1)*(b-1) and 3*b<a*b-r for a,b,c,r in rows)
closed=[(15,66,118),(16,71,131),(17,76,147)]
assert set(closed)<=set(keys)
remaining=[x for x in keys if x not in closed]
chunks=[closed]+[remaining[j:j+6] for j in range(0,len(remaining),6)]
prefix='''import SmallWideDispatch149

/-! Deterministic tuple dispatch for the fixed 102 paired residuals.
This contains no new geometric certificate and no completion claim. -/
namespace RectangularH3.SmallWide.Caps148
open RectangularH3.Backwards107

abbrev NearKey192 := ℕ × ℕ × ℕ

def NearKey192.goal (p : NearKey192) : Prop := Goal p.1 p.2.1 p.2.2

def NearChunk192 (L : List NearKey192) : Prop :=
  ∀ p ∈ L, NearKey192.goal p

theorem NearChunk192.nil : NearChunk192 [] := by
  intro p h
  exact False.elim (List.not_mem_nil h)

theorem NearChunk192.cons {head : NearKey192} {tail : List NearKey192}
    (top : NearKey192.goal head) (more : NearChunk192 tail) :
    NearChunk192 (head :: tail) := by
  intro p h
  rcases List.mem_cons.mp h with equal | contained
  · cases equal
    exact top
  · exact more p contained

'''
s=prefix
for i,C in enumerate(chunks):
 s+=f'def pairedChunk{i}192 : List NearKey192 := ['+', '.join(f'({a},{b},{c})' for a,b,c in C)+']\n'
s+='\ndef pairedChunks192 : List (List NearKey192) := ['+', '.join(f'pairedChunk{i}192' for i in range(len(chunks)))+']\n'
s+='''def pairedCases192 : List NearKey192 := pairedChunks192.flatten

/-- Each field takes only existing fixed-format certificates, in chunks
of at most six. Chunk zero can use the three currently replayed grids. -/
structure PairedProofs192 : Prop where
'''
s+=''.join(f'  chunk{i} : NearChunk192 pairedChunk{i}192\n' for i in range(len(chunks)))
s+='''

theorem PairedProofs192.onMem (proofs : PairedProofs192)
    {p : NearKey192} (has : p ∈ pairedCases192) : NearKey192.goal p := by
  change p ∈ pairedChunks192.flatten at has
  obtain ⟨chunk, hchunk, hp⟩ := List.mem_flatten.mp has
  simp only [pairedChunks192, List.mem_cons, List.not_mem_nil, or_false] at hchunk
'''
s+='  rcases hchunk with '+' | '.join(['h']*len(chunks))+'\n'
s+=''.join(f'  · cases h\n    exact proofs.chunk{i} p hp\n' for i in range(len(chunks)))
s+='''

theorem paired_grid192 (proofs : PairedProofs192) {a b c : ℕ}
    (has : (a,b,c) ∈ pairedCases192) : Goal a b c :=
  proofs.onMem has

#print axioms paired_grid192
end RectangularH3.SmallWide.Caps148
'''
Path('NearPairedCases192.lean').write_text(s)
Path('chunks.json').write_text(json.dumps(chunks,indent=2)+'\n')
