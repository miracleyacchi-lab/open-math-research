import D8FixedTraceEndpoint1248
import D8W0SavedQN1331

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private abbrev cap := case3aD8Cap1104
private abbrev WVars := windowVars (c:=375) (f:=8) cap archiveDim1248 0

def w0ArchiveIndex1331 (k : Fin 56) : WVars :=
  Sum.inr (⟨⟨k.val/8, by have := k.isLt; omega⟩,by
    change 0 ≤ k.val/8 ∧ k.val/8 < 7
    have := k.isLt; omega⟩, ⟨k.val%8, Nat.mod_lt _ (by decide)⟩)

private def w0bankWord : Nat := 0x40000000000000000000400000000000000000004000000000000000000040000000000000000000400000000000000000004000000000000000000048321d1f3b5191db61216e4d25836fbd01c4a1a43d8231e18638886f948e3665f2fb12f0651f3ee9524fc033e561987311d09759d905d444c15a4ea7cb6ddcda3081ed59e127af4c848fe8ceab4f8f4deb49ea2c61050aa5baec7a577e90b93e36f3cdcd629f41ff89f128428c9ba2607b36d5801257aa8bd5ec522a7f6da45f4bbe1ba167a28557484f6cbee75e37abb5bce662946a271c7714417a9961792170009c04baa329fdf7247861d4656ca9570653962df748e961f7e5419a28975cc070bfda399bafb241b24ef3b609d50f4f7120485a145ea3bd367fb0cd716ecd01f5734001b0d21d43ac2addaa212315f545e19c41d3a4be13d6c53865a84614004007da5584c24ad38b30814743432831894ce1ac6f8773a60e954eaf66dd9de374c5088f1a42d99e8e8710d83cd9275e02bcb2e5f5899adb0d02c7e70b286d4bdfb746abfc0daa48ba645e32f26dc82b995c7496b7fa06f6bb3fc275df86750baba95c2517043a3bb3c9d4854527d955c29cf3ef4bbe4a65bf6491c162c86959c3e380fe3a64bb42606de87c0769b2c967edd67bf634a14b46f8648d7cbdf455d72dea35212d313cd17da417
private theorem w0bankWord_read : archiveBankWords1248[0]! = w0bankWord := rfl

private theorem archiveBank_cell (i : Fin 56) (j : Fin 7) :
    archiveBank1248 0 (w0ArchiveIndex1331 i) (⟨j.val, by exact j.isLt⟩) =
      (((w0bankWord >>> (10*(i.val*7+j.val))) % 1024 : Nat) : F) := by
  change (((archiveBankWords1248[0]! >>> (10*((archiveDim1248 0+8*(i.val/8-cap 0)+i.val%8)*archiveDim1248 (0+1)+j.val))) %1024 : Nat) : F) = _
  rw [w0bankWord_read, (show archiveDim1248 0 = 0 by decide), (show cap 0 = 0 by decide),
    (show archiveDim1248 (0+1) = 7 by decide), Nat.zero_add, Nat.sub_zero, Nat.div_add_mod]

private theorem bank_top_check : ∀ (i : Fin 49) (j : Fin 7),
    ((w0bankWord >>> (10*(i.val*7+j.val))) %1024) = D8W0SavedQN1331.B i j := by
  decide +kernel

/-- Ntop used by the saved QN multiplication is read back at precisely the
first 49 physical window-coordinate rows of the frozen bank. -/
theorem w0_archive_Ntop1331 (i : Fin 49) (j : Fin 7) :
    archiveBank1248 0 (w0ArchiveIndex1331 ⟨i.val,by have := i.isLt; omega⟩)
        (⟨j.val,by exact j.isLt⟩) =
      (D8W0SavedQN1331.B i j : F) := by
  rw [archiveBank_cell, bank_top_check]

private theorem bank_free_check : ∀ i j : Fin 7,
    ((w0bankWord >>> (10*((49+i.val)*7+j.val))) %1024) = if i=j then 1 else 0 := by
  decide +kernel

theorem w0_archive_Nfree1331 (i j : Fin 7) :
    archiveBank1248 0 (w0ArchiveIndex1331 ⟨49+i.val,by have := i.isLt; omega⟩)
      (⟨j.val,by exact j.isLt⟩) = if i=j then (1:F) else 0 := by
  rw [archiveBank_cell,bank_free_check]
  split <;> simp [*]

#print axioms w0_archive_Ntop1331
#print axioms w0_archive_Nfree1331
end RectangularH3.LowDeficit.BAND.D8Terminal
