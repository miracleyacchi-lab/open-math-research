import D8W0Tile1312
import D8W0Weight1331
import D8FixedTraceEndpoint1248
import PackedMatPolyCentralBoundedUse1312

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139 RectangularH3.Krylov
open scoped Matrix BigOperators
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
private abbrev radix : Nat := 2^48
private abbrev mark375 : Fin case3aD8Input1104.r := ⟨375,by decide⟩
private def word1 : Nat := 0x40000000000000000000001000000000000000000000040000000000000000000001000000000000000000000040000000000000000000001000000000000000000000040000000000000000000001bf834ed348616bc104311a3906eb4f4c92eef1ec3f66a7830c2ee0f646fbc66c9dfedfb03ee42debcba7b90f22bb37983b19abd6683206b0c18a1cc43294571bc5b16228659187d36b0a1687b274b230e556b2661f51294e41bfbeef6f0cffca451e8ae472d9fb69fc39515f320438c20aa1df957380f62f75679a36d9e2a1453f3f71291567a9956e93e91b6d6d9e1ceba64a76676bae19f6c4d4bea24dd6658e1ee7993a8a3161bfa683fc3df0be6456db3d658a42253130caf454adb2e9b3b87b3997424c7c402941362a8c63ea083fb571697c2afe01c8e8195d0fac03629824c0935e8f063251e5bcc2d45d6d71b262754473b4c589dbcbd46b2423b9f6dfe885c64869c95a61420c67a45f9222818d34a6f08c5c5b47c9089600a9a332c8acc9c9dcf68b79913b116147996638e0bd5cfa6b8477c678fe30b5696fa4deb4c38206fdbc5690b2e140b8a3c41907c003419f8c3dd6f712533213e37c97dcd623265fafb11491ecad601a091cdc89958fd74d978d48543219225cd6830107942e2a218e5612951f32b18bd6016b7c4793517121bf827be61e1263c23318083ad5ec87a3455ead9824f4446ae6beceb161e82c1c59f2ec3f3e4022c6011bf1130cc807bdd3bdd4ce97e88c9729c686eb12c5ab63336008c5ffa1eca6d1e21875306bf6df7c98fcd32b
private theorem word1_read : archiveFreshWords1248[1]! = word1 := rfl
private def u1 (i : Fin 57) (j : Fin 8) : Nat := (word1 >>> (10*(8*i.val+j.val))) % 1024
private def a1 (i : Fin 57) : Nat := 350 * rW0 i
def window0SavedRow0Slice1_1331 (j : Fin 8) : Nat := (#[ 921,215,820,444,300,137,885,285 ] : Array Nat)[j.val]!
private def qt (j : Fin 8) : Nat := (#[ 3768131,3565865,3252570,3563984,4190250,3495607,3523335,3414035 ] : Array Nat)[j.val]!
private theorem u1_read (i : Fin 57) (j : Fin 8) :
    (u1 i j : F) = archiveFresh1248 1 i j := by
  change (u1 i j : F) = ((archiveFreshWords1248[1]! >>> (10*(8*i.val+j.val))) % 1024 : ℕ)
  rw [word1_read]
  rfl
private theorem a1_read (i : Fin 57) : (a1 i : F) =
    case3aD8WindowWeight1104 0 1 * case3aD8C1104 pairBasis mark375 0 i := by
  rw [w0_slice1_weight1331, physical_w0_c375_row0_1312]
  simp only [a1,Nat.cast_mul,Nat.cast_ofNat]

private def packedL : Nat := ∑ i : Fin 57, a1 i * radix^i.val
private def packedR : Nat := ∑ j : Fin 8, ∑ i : Fin 57, u1 i j * radix^(j.val*113+(56-i.val))

set_option profiler true in
set_option profiler.threshold 0 in
private theorem packed_product :
    pack radix (List.ofFn fun j : Fin 8 => digit radix (packedL * packedR) (j.val*113+56)) =
      pack radix (List.ofFn window0SavedRow0Slice1_1331) + 1009*pack radix (List.ofFn qt) := by
  decide +kernel

theorem w0_physical_row0_slice1_spaced1331 (j : Fin 8) :
    (∑ i : Fin 57, (case3aD8WindowWeight1104 0 1 *
          case3aD8C1104 pairBasis mark375 0 i) * archiveFresh1248 1 i j) =
      (window0SavedRow0Slice1_1331 j : F) := by
  have ha (i : Fin 57) : a1 i ≤ 1020000 :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt (rW0_bound i))).trans (by decide)
  have hb (i : Fin 57) (j : Fin 8) : u1 i j ≤ 1020000 :=
    (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<1024))).trans (by decide)
  have H := spaced_central_zmod_of_uniform_bounds1312
    (m:=1) (L:=113) (base:=radix) (width:=904) (p:=1009) (M:=1020000) (Z:=100000000)
    (fun _ => a1) u1 (fun _ => 0) id window0SavedRow0Slice1_1331 qt
    (by decide) (by decide) (fun _ i => ha i) hb (by decide)
    (fun k => by have h := k.isLt;  simp only [Fin.val_zero,zero_mul,zero_add,id_eq]; omega)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by
      simpa only [Fin.sum_univ_one,Fin.val_zero,zero_mul,zero_add,id_eq,packedL,packedR] using packed_product) j
  simpa only [a1_read,u1_read,id_eq] using H

#print axioms w0_physical_row0_slice1_spaced1331
end RectangularH3.LowDeficit.BAND.D8Terminal
