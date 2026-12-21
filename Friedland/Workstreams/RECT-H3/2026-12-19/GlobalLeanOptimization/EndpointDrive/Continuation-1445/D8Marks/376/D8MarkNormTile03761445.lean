import D8MarkNormWords3761445
namespace RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile0
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨0+j.val, by omega⟩
private def qds : Array Nat := #[0x1df225c22511284e23a227da226c23b6263b285e273b26282a722a78253c28502bd82164241a25ad298923b928bf28332e5125dc243c280c238d227025c3255528632a2b2a5e23a523e429ae29d52a51292122cc28dd2fd6250722032b26229e278e2424288b27fa27ed25fb1fb225a62210,0x277e25ef2e942b682b492f6c2afd27d92afb31552b372d3232b22e792efe2f152bd722b529a12ef82b5d2d952df32fe530422cd429582d51276626ed2d432e5830af2ab72a892a5c2af82d532e712e29302828a730bd31c02ddc290c2ed129a8342528eb2967304f2d73291626962d422a35,0x300b36c23d523379335f40c5345335a534053d5633673b963bf73b5b38523c18376f305030f93989367637f637f838b33b183708317c334d2e6330df3c0f39f038bf38273894341733ea3b973be93aab3af2317c39c3404f385e2e9d3a5e2dfb367f2f0935253aa337a535942cef353d3423,0x26752df8353b30d429652fce2bae2d222bea30692ef22af12d3430fe2d8b3044315c27f22b132c462be42a522be2320f34792d8627f627222d882ce72dca2fd2301d313f31442da92793343135b0303b2b3929f431ce323932f8269535f1273e2f9d2a9b2d3d31f1313930f5251a2b6a2d09,0x223e29bd2faf28cf282e30da26922a6d24ee2db82d032a672fe02fd32d7a2d572cdd281d293f28772d0429d730ef2da3322a2c0e2a152bcc297e296d30b82e752c7f30502e602a1127e730bf2fa3318f28772bc32cd6327f2fed259b2ea223a62c9526fa274230362a392b7426ab2a922b9f,0x218c32eb3185310b2c99349e28f42cc52c52368731012ffd331f321533d7315635da298a326130432dbc2ccd322f3110366335e42bee2cdc29b72cca2cec3012359a2e7531ea2e912f1c349e31563040319b2f44340338fd30c42bf331ad2bd130f42eed28df323d2f2c30d92d1e2e8c2c1f,0x22442c1731582af72a212ea6274a2dbc280230162a442fb730bc30342cff314b3243240c2ae92c862b182a412daa330032972d4c2ac82be0294d2a3d2b7f2ac82fda30312ec42bb92aa62d8f2ee72d262d6a271e2bb836cf2fe2291e329526e32ea528dc28ef2ee82b4b2d6422aa319b2c3e]
private def q (i : Fin 7) (j : J) := (qds[i.val]! >>> (16*j.val)) % 65536
private theorem checked : ∀ i : Fin 7, (∑ j : I, left (row i) j * word j) =
    pack beta (List.ofFn (res (row i))) + 1009*pack beta (List.ofFn (q i)) := by decide +kernel
theorem normalized (i : Fin 7) (k : J) :
    (∑ j : I, (left (row i) j : ZMod 1009) * mark376Physical1422 (markRow j) k) =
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
end RectangularH3.Case3aD8Gale.MarkNorm3761422.Tile0
