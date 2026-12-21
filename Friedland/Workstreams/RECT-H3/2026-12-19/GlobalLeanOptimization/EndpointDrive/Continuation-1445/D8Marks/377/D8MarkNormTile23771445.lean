import D8MarkNormWords3771445
namespace RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile2
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (j : Fin 7) : I := ⟨14+j.val, by omega⟩
private def qds : Array Nat := #[0x31512e972f34304c302835d933f9329936303283204728062e26251836bb336133a12bfe2f2f2baa2b0e3293283d2cb7282a2f8c25eb2f0e341731422ec82fea3660205c2e7d36c9287827442fd02cf030db313b306e32a529182aa630852a8730c4278232a92e262ac1377327142ae92c1a,0x31692e163231340f32be352433cf2f18343233091ec62d8d2d8926a536f032b530b6294e31762e27293f31ff29b42cb92a4131d129c32db538c32d2a2d52324b356e23bd299133d429d9245f3165305f29212f1f30dc34d32b0c29c236512a6f2f632d9b2e562fd42e323ec829452c2d2d52,0x3ac034d934da35753d203eee3f3f36073f77411f25d033ae35c432013dc73bad39952e4e3631362e34103aab36a231272e5c395f2b4638383cd43bd137373a673c82296431af3b0c301a30fa3b493c57391d37463b313a0f32db37653a9731bf396a3871380f35d7334b42df309c32ec373b,0x2f052c0a308f2ea3337a32e633f42e3a345e33271f8c2a642dca265233bf2ed02f7e2a2d30982e22261431142d26295d263a3166258e2e85366530492f1d33b42ed322ee25a532a9268426f332ec2f042fe3318c341b378d29c32d5a3331299f2fdb2c5d2e6e2d5e309d3b1228452b5d3118,0x3426281e329f32b0331334df340031a134fc32db22682beb319c292935ee316f2cea29f534ea2ec128fe357e318b2f372c9134e522d22f44357533cc30783635323b247a2df636912f1c2bfc336833f72fcc30d933fc34292e862eb9313f29eb33e3329930e7340b2d1c38c627202b5e2d85,0x381834b03d4b3d813e1844e53c4940b942d13c04253b34f636592de13f6b3e0638f630bd3bd6394631353e2f36f2370533b93e2b2dec381240183a283c6b3c703c532b6e373840d635a6308d3dc83885344639e838aa3be1361434b1395f2f403d2f358638bc3a19348a42092d8a32773401,0x40b6372641e93e8e469845cf41b73dce43c6425428a635763e18344c44423f1e401537ab3ba3376236b943b83c2a35da35643f95350a3b6d44e9424e3e1f3e2a3f4a2dd2318642c939f134e23c7c3dd23bd340f73fbe3ecb37003ae54200331b3aec390d3e16398a39504bb4344a37c93bb1]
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
end RectangularH3.Case3aD8Gale.MarkNorm3771422.Tile2
