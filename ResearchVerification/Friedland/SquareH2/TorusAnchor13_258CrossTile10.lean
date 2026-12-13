import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258DirectCross
import ResearchVerification.Friedland.SquareH2.ReducedIndexChunks

namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
open HeadCoreFactorPort

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_0 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (0 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (0 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_1 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (1 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (1 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_2 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (2 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (2 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_3 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (3 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (3 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_4 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (4 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (4 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_5 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (5 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (5 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_6 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (6 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (6 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_7 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (7 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (7 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_8 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (8 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (8 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_9 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (9 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (9 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_10 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_11 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (11 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (11 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_12 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (12 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (12 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_13 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (13 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (13 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_14 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (14 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (14 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem crossTile_10_15 : ∀ i j : Fin 8,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ ReducedIndexChunks.index (by decide : 0 < 126) (15 : Fin 16) j →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) (ReducedIndexChunks.index (by decide : 0 < 126) (15 : Fin 16) j))=true := by
  simp only [cross_direct_eq]
  decide +kernel

theorem crossChunk10 : ∀ i : Fin 8, ∀ c : Fin 126,
    ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data
      (ReducedIndexChunks.index (by decide : 0 < 126) (10 : Fin 16) i) c)=true := by
  intro i
  apply ReducedIndexChunks.all_of_chunks (c := 16) (by decide) (by decide)
  intro j
  fin_cases j
  · exact crossTile_10_0 i
  · exact crossTile_10_1 i
  · exact crossTile_10_2 i
  · exact crossTile_10_3 i
  · exact crossTile_10_4 i
  · exact crossTile_10_5 i
  · exact crossTile_10_6 i
  · exact crossTile_10_7 i
  · exact crossTile_10_8 i
  · exact crossTile_10_9 i
  · exact crossTile_10_10 i
  · exact crossTile_10_11 i
  · exact crossTile_10_12 i
  · exact crossTile_10_13 i
  · exact crossTile_10_14 i
  · exact crossTile_10_15 i

#print axioms crossChunk10
end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
