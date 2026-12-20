import G29FrozenRow34Bridge
namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
open RectangularH3.Packet.G29Packed
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

namespace R34B0N23
def ut (j : Fin 23) : Nat :=
    (#[0x383,0x7d516,0x29b47fd7,0x5cb15246ff,0x13e1e1662938b,0xe9d05b88425a5c8,0xde816fcd41f48300c,0x4332f1a6e79a418dde7,0x2f166a0b6a5cda5bda980d6,0xb89133da8f591ebbd0f61a2a5,0x7e8b6f9cd5e62440397893aa7ea,0x776fdaaa67aafdbc245c27b93a84c8,0x2cd0c4b463184f56e3ac80e3ec5355c03,0x347adc0be846db22facf2149daedbd804bd,0x28e34eec0b841be94880d19347d75b6d5aadd9,0x263331d2c0b021c9b7e608a3c7a471df7d73c14c,0x2cab51faa3447fbb851441c93cf9765a801e2e431df,0xd16f5a43da101b9ccaa7cabc6365c7eb0b90e9f322d5b,0x1a4864f5e3cf17938d57c975fb5b0b1e71640a23a22f4023,0x9fae28b89d071ad196ad3ac3aa0cbb4f08cf93ed76019789cd,0x203c3196df3c4ae45d2f78fc4b1a6ad4beba546437cc8b2484caf,0x1868d95e270cc0166d85270d8af169b4c9ee8be748058f6c6336bed,0x3e47c6b6d98bdbb548a404cb82b1c2a3178fb281c4977e397a43806662] : Array Nat)[j.val]!
def x (_ : Fin 1) : Nat := 91
def y (j : Fin 23) : Nat := (#[390,562,73,708,200,620,871,555,161,446,809,641,484,760,490,18,304,542,327,342,535,420,771] : Array Nat)[j.val]!
def corr (_ : Fin 1) (j : Fin 23) : Nat := (#[1094,1465,1632,1705,1648,2453,2991,3460,4046,3589,4165,5514,3683,4912,4349,5416,4711,5967,4616,4808,7803,6067,6956] : Array Nat)[j.val]!

theorem bounds : ∀ j : Fin 23,
    (∑ k, row34L k * row34U ut k j) + 1009*1008 < 2^31 ∧
      x 0*y j+1009*corr 0 j < 2^31 := by decide +kernel
theorem packed :
    (∑ k, pack ((2^31:Nat)^23) (List.ofFn fun _ : Fin 1 => row34L k) *
      pack (2^31) (List.ofFn (row34U ut k))) +
      1009*packRows (2^31) (fun _ : Fin 1 => fun _ : Fin 23 => 1008) =
    pack ((2^31:Nat)^23) (List.ofFn x) * pack (2^31) (List.ofFn y) +
      1009*packRows (2^31) corr := by decide +kernel

#print axioms bounds
#print axioms packed
end R34B0N23
end
end RectangularH3.External.G29
