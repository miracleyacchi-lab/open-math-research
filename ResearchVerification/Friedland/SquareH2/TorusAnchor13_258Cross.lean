import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile00
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile01
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile02
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile03
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile04
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile05
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile06
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile07
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile08
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile09
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile10
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile11
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile12
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile13
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile14
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258CrossTile15

namespace ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
open HeadCoreFactorPort

theorem cross_checked : ∀ b c : Fin 126, b ≠ c →
    HeadCorePackedCheck.crossOK (crossMatrix (a:=13) (h:=6) (k:=4) data b c)=true := by
  apply ReducedIndexChunks.all_of_chunks (c := 16) (by decide) (by decide)
  intro b
  fin_cases b
  · exact crossChunk0
  · exact crossChunk1
  · exact crossChunk2
  · exact crossChunk3
  · exact crossChunk4
  · exact crossChunk5
  · exact crossChunk6
  · exact crossChunk7
  · exact crossChunk8
  · exact crossChunk9
  · exact crossChunk10
  · exact crossChunk11
  · exact crossChunk12
  · exact crossChunk13
  · exact crossChunk14
  · exact crossChunk15

#print axioms cross_checked
end ResearchVerification.Friedland.SquareH2.TorusAnchor13_258
