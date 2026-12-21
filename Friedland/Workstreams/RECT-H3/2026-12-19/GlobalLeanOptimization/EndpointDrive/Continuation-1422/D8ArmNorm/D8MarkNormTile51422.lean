import D8MarkNormWords1422
namespace RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile5
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨35+j.val, by omega⟩
private def qds : Array Nat := #[0x39d73ab5337e41af2d7038e933d4368c37ee3556304a36272b323a39303334932cfe31b1331d2bbe2d2d385f317b314e2f0639413298330428e832e833d4328c2d33338932f22d072e5a39b534fd31823e2026e6367c2e71329831a02e83312035ba3e4139033b142d8c368f346729d638b5,0x3bf03b3a33fd3f7d32643c883434347037e1328a2fbb397f2f843b21308236bd2bcd357f336d323c2e3c37db31a73159332a3a2c3306388f2d38358d32db353a311033c634b12ad12c0c395f339a318b3da92c6d385c2f0f33bb35552cef365331ae3f1a347639af2c6e34f32ee32977373e,0x391e40bb3b0b443f361b3a323b4731323a2734ed3312347d31633dc0351539fd331e2fd6314f31c232f33e3335563642357d3b2d3b3d3cb12e1935f037d13ab4312a38743a65320b31873eac3b773a203ded2bd939ed306137e236e836c5364335763d933d9439e4301b3a6431e22ca03914,0x353b39d2334d3a412c4c34722b912f882e102eaa2e4d32402887340e2fd631ad23362e742fdc2b722b70340327a92b2b2d5831c1308032dc2a9f2dfb2e592d9329242e8030b9285f2602363930602f8b35bc27032f592a792a972d3f25f931e62fc4340a30a135f82d9e32e52c5526c53624,0x2c2b308e2ef838262a5b2c5f2dae27c431622d0226c92aaa26542ffd28e82cd225b02af929dc25ff25442cdd28852716294230bc2f6c2c3326b02c192bbe2b7827322c412b452ab227152f32299a314f30d921b530c82a662a9e2d032f5028ec2a5f324d2f882fc0277c2ed028da22a22ea6,0x38eb3d0233283bb22d9a3606311534223360337c2f52391b2d3a39302f4e35042f472c76315731072fd4387a302e308e3238377b34772fa22534323c32f62eb52cb5361831722cec293c3b8235d730303828296333c629f732d630c931b5350e318738ee36193dd32a9535332a6f2c7437c8,0x306f35d2341438922c7f35832c332c5d30b82e6827da2d4627d62d312a173330272f28aa29092a8f2202316d284a2a132c4a31383117306d25b42fa1325432692a3831242e3d268e28f935132acb2a8b354022ee31822b472e152e19321e300331af34d03057341329c52e1d285625c03235]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark375Physical1422 (markRow j) k) =
      (res (row i) k : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => left (row i)) c (fun i => res (row i)) q word words_read
    (fun i => raw_fit (row i))
    (fun i => res_bound (row i))
    (by
      intro i j
      have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) j
      change _ < 67108864
      omega)
    checked i k
  simpa only [c_physical] using e
#print axioms normalized
end RectangularH3.Case3aD8Gale.MarkNorm3751422.Tile5
