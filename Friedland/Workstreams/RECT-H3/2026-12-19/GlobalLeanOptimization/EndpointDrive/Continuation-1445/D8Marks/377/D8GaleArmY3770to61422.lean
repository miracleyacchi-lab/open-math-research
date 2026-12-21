import D8NWordRead1445
import D8GaleArm1422
namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private def armSlot1422 (a : Fin 6) : Fin 37 := ⟨0+a.val, by have := a.isLt; omega⟩
private def rw' : Array Nat := #[0x3cb52f357e6b2c89e433306dcc2bcf84d4c6d8ed933607946e061e56f69a9e71517ac80e5253eeefa692aa58a86879b9ab69c60e1cc9192a930494420de04ba5c9f96f95289bc4d,0x25450034d806b202517f62c490523fa7e3f4d84e21501481a0a80a040e6f4994f5b286689b71bfcc1a083136e183e2b10705fa6085a3e96bf08291305aa742bf15ba2e8cbb96027,0x33f45e792228fbf3d0128ac8dcd654e3e9743d9c8c7a592006c11afe4701cf27ec465fe2ca96bffb6e63483d0fc0ac4f19baf85e6f1ee06c8eb72ab5bc2713dc1153e32cb73a371,0x176b880751eb17c23d79e3666ad294d032559525c7cd3299ddba9c30df1ad7bd1b57ee294c16fdeb1b80958e2cc254796cd4ec4ecef8f289997e56010f4662e13c8d9caf26caf9b,0x3c0cd20908d67ee66dcedf4aac42a5a56025e81973659d0a91ca42e6ed38948ea1b997b765f70be83875883fe85f76f7d3078cc78a8b8e21574b364965e5bf53c1e346ad9fb6f86,0x2acbe96729ec9376789cba8815a95e16d2ccd6dac40a4dc3b5566a0ee740ed41dec20a43923470776dea25dbc170958986be556f832a1001b8b71189e82470f4a30671d7e2eb97]
private def qw : Array Nat := #[0xc500cf00a780d4c0d1b0bd80e5e07b304c90b550a7309a50b70084d0e540ab409a1083d08e60c960d070e9e0ba71024092e0a990a850e7f0bab0c720aec0c8909cc08710aad0a910d710ccb08550aaf0661089c0b6608e60e440d7108de080808080a0b0f880b000a2c0c210ba60a960f4a,0x8ed0cd80cb30a170e80083c0f03099c0eeb0a570acd0c000f0a0b6b0e4405eb0a5f07f90dd80c540d8e0b860bc709fd0b820da209a20aa2101009c70efe0d230c3e06f110f10b030db809eb09620d2f0e2c0c1b0b26099e0fcd095b0a600aaa0ff30a3a072b0cab10bf09da086106820869,0xe670ad809380be609530ec409cd0cfa0c33099b091d096f0bc60d370aba0ab209500b670e160bda0ade0dcd09420d960a210c080e380b470bea0dcb0d900b6909a50cb50c710a91098d0d3908710c1e09910cd50c410ab508480d190dcf0df80aa10d2f0ef30e4d0c510905082f0c850aec,0x93609260a990e3d0c4f0b0a0bc108440cbd0f230b0108e5096a0bbb0b1d093908ed0a4d07f80afb0a2206fa07780bd70d370b8209ea087110c90d5a099807690ae10d2f0ac80ae80cac0c4f0c0a0d1b0b3e0f68076e093509960da4069f09c30c260d4f0b97098e09fa092009fc0b700abe,0xcaf0b1a0b120ac408f10b1207350db60a1a0a300a7c09d3078e09fd078009a00d270c9a0b1e0e7f0a890d730d380cbf08400bf10db20dba09fe0ef109e40a3e087b0d0e092d0911094f09620ae6065f09550d620c7e07e80d970a150d3d08e009c50d710b6209dc0b0209d20aef062f09a3,0x7380f2b0d960d24096f08e60ad4080609830e040c3c083f09d30c8c0bcf07690a850ccb09820dac080d0c4907ce0b850d6209ff0b0c08e40bc30a7506ec085809a308a90d510a15101e0be20cf509931241095b0b200d1c0e860a550de40ba6087b0b6a0b0909a40ed50b8609fc0b0e0d41]
def armY377Result0to61422 (a : Fin 6) (k : Fin 57) : Nat := (rw'[a.val]! >>> (10*k.val)) % 1024 % 1009
private def q (a : Fin 6) (k : Fin 57) : Nat := (qw[a.val]! >>> (16*k.val)) % 65536
private theorem rowpack :
    ∀ a : Fin 6, (∑ i, xn 377 i * nWordCached1445 i (armSlot1422 a).succ) =
      pack pairBase (List.ofFn (armY377Result0to61422 a)) + 1009 * pack pairBase (List.ofFn (q a)) := by
  decide +kernel

theorem arm_y377_physical0to61422 (a : Fin 6) :
    ∀ k, (∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,(armSlot1422 a).succ)) k) =
      (armY377Result0to61422 a k : ZMod 1009) :=
  actual_yarm_word1422 _ (armSlot1422 a).succ _ _ (fun _ => Nat.mod_lt _ (by decide))
    (fun k => by
      have hR : armY377Result0to61422 a k < 1009 := Nat.mod_lt _ (by decide)
      have hQ : q a k < 65536 := Nat.mod_lt _ (by decide)
      have h := Nat.add_le_add (Nat.le_of_lt_succ hR)
        (Nat.mul_le_mul_left 1009 (Nat.le_of_lt_succ hQ))
      exact lt_of_le_of_lt h (by decide)) (by simpa only [nWord_cached_read1445] using rowpack a)
#print axioms arm_y377_physical0to61422
end RectangularH3.Case3aD8Gale
