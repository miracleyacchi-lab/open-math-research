import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile4
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨28+j.val, by omega⟩
private def qds : Array Nat := #[0x31142ac330d62f0b362b35da30b32f19357231071ce3278e2b8c2734346131122bb529bb30cd29b92655329929092aaf29892b7e25322da133b1301a2e432cf531e323812612339a288625f133182db62de0324d2e962e772aeb2c7a2f5a259e30362b8e2e6628e32c3f3a4524de26842a8f,0x2ff72a542dfe2e4f328132d82d762ce72fe02f4a1e242cca2a14278b32162c392edc272e2f1b2df82733315d2aaf25d7282b2d8126632a9533f32d5c2eea2eb82f4222f0261231fa29ff24b72dc52e882a872cbd30a42fab250529532fe624492a8c27e82eee29a02be33939274c29cb2c3f,0x32952f9131f5314e34f538693181327939a931611f29296d2fca28b036082cf635712c512d9d30a42987350c2cee28fe2a2a319b285430fd3804357631f32dc131d628ab29e53a1e28582c6434302f01331a2fb6333634f929482ab735e82ba5309f2cf12f0b2af92eea3edc28f92bd22d64,0x39e634ac370b387e40cc41133c953b373d033fb724ac385c34c031b13c09391139f52fc735c5365d34383b9a34892efc318638e12da1385d402f398a388b39a538c12be42ed53cdf2dc12e0d37303c9335a937993a643c562f1a34c43a282eb43b8c349536bc3315362141cd2e6833253717,0x2e1d2d72304731692f22336e2f8e32aa346f2fc51ea4254f2f8f240c315d2e9c34e22d4a2ef72f3a29903257271126d22510314625fb2ca7347a32d42ae433643158206b267c31dd2a0424f82dc02a3f31802fe23468348728ea28ba31cc294f2f7b2a582da4297f299336d827842a622de2,0x35ef2c262fda335a357a366b34b231b335722ff71bb228ed2e19277431152ee930f826722d1330c829bb33622c332b57278b31c924642cf3378d2e652e8234c933c3228629a735d92b1f27392ea52dc6301e2f14312732d82c9f27562fe525c82e432e0932432bdb2ddc3e11264f29bf2b91,0x2d0828fb2b6530922f1d31d42ce32f3431a52aef212825ec2eee22a631752d1530f227e1341f2b83237731c52a462b3422902f572473303e2f8b31d32f372f9f30d822712a7c38d72b5628623044264d30f4333d2f7e316d28cf297e31362abb2dbf2856318c2d152c8a3615256e25512bd8]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark377Physical1422 (markRow j) k) =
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile4
