import MidRotorAtlas
namespace RectangularH3.Packet.Upper
def checked (z : Nat) : Bool :=
  Rotor.probe (z%32) (z/32%128) (z/4096%512) (z/2097152)
end RectangularH3.Packet.Upper
