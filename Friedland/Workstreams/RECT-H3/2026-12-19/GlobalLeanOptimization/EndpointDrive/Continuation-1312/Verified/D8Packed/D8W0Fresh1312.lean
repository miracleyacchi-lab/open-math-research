import D8W0Weight1312
import D8W0Tile1312
import D8FixedTraceEndpoint1248

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix RectangularH3.Packet.G29Packed D8WidePair1139
open scoped Matrix BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private abbrev base : Nat := 2^48
private abbrev mark375 : Fin case3aD8Input1104.r := ⟨375,by decide⟩
private def word0 : Nat := 0x4000000000000000000000100000000000000000000004000000000000000000000100000000000000000000004000000000000000000000100000000000000000000004000000000000000000000153ba62c27b7ee529aafc139bf889fa29997f94acdf9f93228466db5ad7c03b98e048fe6a98f4ae0795d776d2dd1a949a5d5c44c64ad116b86e28cfd052bd768aa25560c4a292a557e28f5c5231f58436471353e893c6fbdafb072a8842777ac501670dff94d9767c96ecc23b4c5f1e76bd7fbb25af942f8e9ded87458b992a533ea8bd30a731997b17e5734664cc3e5a361ceb936e8c23feb660f3afb95b5ed3b4c18d4b98dc67b25b075ccf24c65c3c866973343534c2d4e2b0f5b31ded1fa71a91951061d217e1a15624858d60dda3b595c8cae4b87b6c46e5a9a55c35c4a68f9057a0678cd5712ce01e45ec45299598f31e30d6889a2dcab3a9e033bacfd8ec232fd85a0fabbd8b67c5c78034dc9729f507a6b820291e5532719cecf1715634858ff37426b8823aeb5cd807594a51fb1f97e5009498b1c452744a7acd9184303ddf66c25d299da6d3f0f6e78d42743d538aaeb3a0d1db625bc2e0cadf1097422fb67223be3fd7beca9f792a662ba0c2b314cde3b2bebb25b2d5a5bafc4a47a2477aff5069bc62f8ce58dcce19afce2c97b7cb271234d3192a2bcdb9652569def17b64b838238aaed6bb60384e285baf2199a46d7c9ce226164ca005ab29e30e1cb604f2fe815d32e3e38a0581b4319c75b94312e7645599024da8b80acbd20f9a6d709842595aedb4
private theorem word0_read : archiveFreshWords1248[0]! = word0 := rfl
private def u0 (i : Fin 57) (j : Fin 8) : Nat :=
  (word0 >>> (10*(8*i.val+j.val))) % 1024
private def a0 (i : Fin 57) : Nat := 832 * rW0 i
def window0SavedRow0Slice0_1312 (j : Fin 8) : Nat :=
  (#[ 478,577,108,202,874,398,284,464 ] : Array Nat)[j.val]!
private def q0t (j : Fin 8) : Nat := (#[ 9780162,7439407,10188756,7890198,8858614,8510098,9659556,7021424 ] : Array Nat)[j.val]!
private def w0 (i : Fin 57) : Nat := pack base (List.ofFn (u0 i))

private theorem u0_actual (i : Fin 57) (j : Fin 8) :
    (u0 i j : F) = archiveFresh1248 0 i j := by
  change (u0 i j : F) = ((archiveFreshWords1248[0]! >>> (10*(8*i.val+j.val))) % 1024 : ℕ)
  rw [word0_read]
  rfl

private theorem packed_w0 :
    (∑ i : Fin 57, a0 i * w0 i) = pack base (List.ofFn window0SavedRow0Slice0_1312) +
      1009 * pack base (List.ofFn q0t) := by decide +kernel

/-- Window zero's first actual retained row, on the eight columns of its
first fresh slice. The right operand is the original archive word readback,
and the left operand is the physical row C375 with its physical weight. -/
theorem w0_physical_row0_slice0_tile1312 (j : Fin 8) :
    (∑ i : Fin 57, (case3aD8WindowWeight1104 0 0 *
          case3aD8C1104 pairBasis mark375 0 i) * archiveFresh1248 0 i j) =
      (window0SavedRow0Slice0_1312 j : F) := by
  have ha (i : Fin 57) : (a0 i : F) =
      case3aD8WindowWeight1104 0 0 * case3aD8C1104 pairBasis mark375 0 i := by
    rw [w0_slice0_weight1312, physical_w0_c375_row0_1312]
    simp only [a0, Nat.cast_mul, Nat.cast_ofNat]
  have hb (k : Fin 8) : (∑ i : Fin 57, a0 i * u0 i k) < base := by
    calc
      _ ≤ ∑ _i : Fin 57, (1009*1009)*1024 := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 832 ≤ 1009) (Nat.le_of_lt (rW0_bound i)))
          (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
      _ = 57*((1009*1009)*1024) := by simp
      _ < base := by decide
  have hr (k : Fin 8) : window0SavedRow0Slice0_1312 k < 1009 := by
    fin_cases k <;> decide +kernel
  have hf (k : Fin 8) : window0SavedRow0Slice0_1312 k + 1009*q0t k < base := by
    fin_cases k <;> decide +kernel
  have H := zmod_matmul_of_exact_packed_rows1312 (B:=base) (p:=1009) (by decide)
    (I:=Unit) (fun _ => a0) u0 (fun _ => window0SavedRow0Slice0_1312) (fun _ => q0t)
    w0 (fun _ => rfl) (fun _ => hb) (fun _ => hr) (fun _ => hf) (fun _ => packed_w0) () j
  simpa only [ha,u0_actual] using H

#print axioms w0_physical_row0_slice0_tile1312
end RectangularH3.LowDeficit.BAND.D8Terminal
