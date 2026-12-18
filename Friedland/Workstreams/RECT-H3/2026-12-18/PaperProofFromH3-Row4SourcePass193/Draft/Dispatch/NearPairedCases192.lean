import SmallWideDispatch149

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

def pairedChunk0192 : List NearKey192 := [(15,66,118), (16,71,131), (17,76,147)]
def pairedChunk1192 : List NearKey192 := [(16,78,139), (16,81,145), (17,71,128), (18,66,134), (18,69,149), (18,103,187)]
def pairedChunk2192 : List NearKey192 := [(19,67,124), (19,68,127), (19,70,130), (19,71,127), (19,72,128), (19,75,136)]
def pairedChunk3192 : List NearKey192 := [(19,76,143), (20,65,124), (20,65,151), (20,66,124), (20,69,127), (20,70,127)]
def pairedChunk4192 : List NearKey192 := [(20,70,144), (20,72,133), (20,75,147), (20,78,154), (20,79,158), (20,89,176)]
def pairedChunk5192 : List NearKey192 := [(21,65,143), (21,67,134), (21,67,136), (21,67,144), (21,68,136), (21,68,140)]
def pairedChunk6192 : List NearKey192 := [(21,69,145), (21,72,147), (21,73,152), (21,78,156), (21,91,184), (21,93,186)]
def pairedChunk7192 : List NearKey192 := [(21,95,195), (21,96,200), (22,68,145), (22,73,135), (22,73,158), (22,75,135)]
def pairedChunk8192 : List NearKey192 := [(22,75,140), (22,76,139), (22,78,166), (22,79,143), (22,79,145), (22,82,151)]
def pairedChunk9192 : List NearKey192 := [(22,88,157), (22,91,163), (23,65,123), (23,65,125), (23,66,125), (23,66,126)]
def pairedChunk10192 : List NearKey192 := [(23,66,127), (23,67,126), (23,67,130), (23,68,133), (23,69,128), (23,69,132)]
def pairedChunk11192 : List NearKey192 := [(23,71,137), (23,74,140), (23,74,147), (23,76,148), (23,76,149), (23,77,145)]
def pairedChunk12192 : List NearKey192 := [(23,77,153), (23,78,154), (23,79,152), (23,79,157), (23,81,149), (23,81,152)]
def pairedChunk13192 : List NearKey192 := [(23,82,156), (23,82,157), (23,83,165), (23,83,195), (23,84,154), (23,85,160)]
def pairedChunk14192 : List NearKey192 := [(23,85,161), (23,87,160), (23,87,168), (23,93,180), (23,94,213), (23,105,196)]
def pairedChunk15192 : List NearKey192 := [(23,109,207), (24,65,126), (24,65,130), (24,66,135), (24,66,164), (24,67,132)]
def pairedChunk16192 : List NearKey192 := [(24,68,137), (24,69,171), (24,70,146), (24,72,148), (24,76,188), (24,78,154)]
def pairedChunk17192 : List NearKey192 := [(24,79,156), (24,80,163), (24,82,201)]

def pairedChunks192 : List (List NearKey192) := [pairedChunk0192, pairedChunk1192, pairedChunk2192, pairedChunk3192, pairedChunk4192, pairedChunk5192, pairedChunk6192, pairedChunk7192, pairedChunk8192, pairedChunk9192, pairedChunk10192, pairedChunk11192, pairedChunk12192, pairedChunk13192, pairedChunk14192, pairedChunk15192, pairedChunk16192, pairedChunk17192]
def pairedCases192 : List NearKey192 := pairedChunks192.flatten

/-- Each field takes only existing fixed-format certificates, in chunks
of at most six. Chunk zero can use the three currently replayed grids. -/
structure PairedProofs192 : Prop where
  chunk0 : NearChunk192 pairedChunk0192
  chunk1 : NearChunk192 pairedChunk1192
  chunk2 : NearChunk192 pairedChunk2192
  chunk3 : NearChunk192 pairedChunk3192
  chunk4 : NearChunk192 pairedChunk4192
  chunk5 : NearChunk192 pairedChunk5192
  chunk6 : NearChunk192 pairedChunk6192
  chunk7 : NearChunk192 pairedChunk7192
  chunk8 : NearChunk192 pairedChunk8192
  chunk9 : NearChunk192 pairedChunk9192
  chunk10 : NearChunk192 pairedChunk10192
  chunk11 : NearChunk192 pairedChunk11192
  chunk12 : NearChunk192 pairedChunk12192
  chunk13 : NearChunk192 pairedChunk13192
  chunk14 : NearChunk192 pairedChunk14192
  chunk15 : NearChunk192 pairedChunk15192
  chunk16 : NearChunk192 pairedChunk16192
  chunk17 : NearChunk192 pairedChunk17192


theorem PairedProofs192.onMem (proofs : PairedProofs192)
    {p : NearKey192} (has : p ∈ pairedCases192) : NearKey192.goal p := by
  change p ∈ pairedChunks192.flatten at has
  obtain ⟨chunk, hchunk, hp⟩ := List.mem_flatten.mp has
  simp only [pairedChunks192, List.mem_cons, List.not_mem_nil, or_false] at hchunk
  rcases hchunk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h
    exact proofs.chunk0 p hp
  · cases h
    exact proofs.chunk1 p hp
  · cases h
    exact proofs.chunk2 p hp
  · cases h
    exact proofs.chunk3 p hp
  · cases h
    exact proofs.chunk4 p hp
  · cases h
    exact proofs.chunk5 p hp
  · cases h
    exact proofs.chunk6 p hp
  · cases h
    exact proofs.chunk7 p hp
  · cases h
    exact proofs.chunk8 p hp
  · cases h
    exact proofs.chunk9 p hp
  · cases h
    exact proofs.chunk10 p hp
  · cases h
    exact proofs.chunk11 p hp
  · cases h
    exact proofs.chunk12 p hp
  · cases h
    exact proofs.chunk13 p hp
  · cases h
    exact proofs.chunk14 p hp
  · cases h
    exact proofs.chunk15 p hp
  · cases h
    exact proofs.chunk16 p hp
  · cases h
    exact proofs.chunk17 p hp


theorem paired_grid192 (proofs : PairedProofs192) {a b c : ℕ}
    (has : (a,b,c) ∈ pairedCases192) : Goal a b c :=
  proofs.onMem has

#print axioms paired_grid192
end RectangularH3.SmallWide.Caps148
