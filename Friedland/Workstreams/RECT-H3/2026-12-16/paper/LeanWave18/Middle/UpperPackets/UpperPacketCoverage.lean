import UpperPacketBridge
import UpperPacketData0
import UpperPacketData1
import UpperPacketData2
import UpperPacketData3
import UpperPacketData4
import UpperPacketData5
import UpperPacketData6
namespace RectangularH3.Packet.Upper

def selected (a b c : ℕ) : Prop :=
  InInterval data0 a b c ∨
  InInterval data1 a b c ∨
  InInterval data2 a b c ∨
  InInterval data3 a b c ∨
  InInterval data4 a b c ∨
  InInterval data5 a b c ∨
  InInterval data6 a b c

theorem grid_selected {a b c : ℕ} (hs : Strict a b c) (h : selected a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h|h|h|h
  · exact grid_interval hs good0 h
  · exact grid_interval hs good1 h
  · exact grid_interval hs good2 h
  · exact grid_interval hs good3 h
  · exact grid_interval hs good4 h
  · exact grid_interval hs good5 h
  · exact grid_interval hs good6 h
#print axioms grid_selected
end RectangularH3.Packet.Upper
