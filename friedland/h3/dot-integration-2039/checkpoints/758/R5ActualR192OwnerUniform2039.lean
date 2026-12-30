import R5ActualR192Radial2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import FAR5OriginalArmNatReadGeneric2039

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1922039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime192⟩

/-- Same explicit typed arm-index embedding as ACTUAL r207 Owner000 V4.
One symbolic theorem for every original r192 owner, not eighty-one
independent geometric proofs. All finite input checks remain parameters. -/
def ownerSelectionUniform192 (S : IndexEmbeddingData2039) (ok:S.valid 32 34) : Fin 32↪Arm 13 21 :=
  (S.embedding 32 34 ok).trans ((finSumFinEquiv : (Fin 13 ⊕ Fin 21) ≃ Fin 34).symm.toEmbedding)

def ownerNatUniform192 (t:Fin 81) (S:IndexEmbeddingData2039) : Fin 32→Fin 162→Nat :=
  originalArmNat2039 1009 13 (fun i=>(Xrows[t.val]!)[i]!) (fun j=>(Yrows[t.val]!)[j]!)
    (fun i=>S.forward[i.val]!) (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)

def ownerPhysicalUniform192 (t:Fin 81) (S:IndexEmbeddingData2039) (ok:S.valid 32 34) :=
  selectedArmTable2039 radialChart (markData.active t) (ownerSelectionUniform192 S ok)

theorem ownerPhysicalNat_eq_uniform192 (t:Fin 81) (S:IndexEmbeddingData2039) (ok:S.valid 32 34) :
    ownerPhysicalUniform192 t S ok=natRectMatrix 1009 (ownerNatUniform192 t S) := by
  let X : Nat→Nat:=fun i=>(Xrows[t.val]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[t.val]!)[j]!
  have selRead (i:Fin 32) : (finSumFinEquiv (ownerSelectionUniform192 S ok i)).val=S.forward[i.val]! := by
    let J : Fin 13⊕Fin 21≃Fin 34:=finSumFinEquiv
    change (J (J.symm (S.embedding 32 34 ok i))).val=(S.embedding 32 34 ok i).val
    exact congrArg (fun z : Fin 34 => z.val) (J.apply_symm_apply (S.embedding 32 34 ok i))
  exact active_selected_armNat_read2039 (p:=1009) markData t X Y
    (fun _=>rfl) (fun _=>rfl) (ownerSelectionUniform192 S ok)
    (fun i=>S.forward[i.val]!) (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem ownerPhysicalRead_uniform192 (t:Fin 81) (S:IndexEmbeddingData2039) (ok:S.valid 32 34)
    (A:PackedRectLiteral2039)
    (hWidth:∀i:Fin 32,A.left[i.val]!<1009^162)
    (hRead:∀i:Fin 32,pureEncode192 1009 162 (ownerNatUniform192 t S i)=A.left[i.val]!) :
    ownerPhysicalUniform192 t S ok=A.L 32 162 1009 := by
  rw [ownerPhysicalNat_eq_uniform192]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · exact hWidth
  · intro i
    rw [←pureEncode_eq]
    exact hRead i

theorem ownerWRead_uniform192 (A:PackedRectLiteral2039) (hPack:Fpack=A.right) :
    radialW=A.R 81 162 1009 := by
  unfold radialW PackedRectLiteral2039.R
  rw [hPack]

/-- Actual two packed products, once symbolically connected. At GF1009
same RREF is the original dedicated A, no extra P4 transpose-kernel A.
No rank premise, every per-owner literal product remains explicitly checked. -/
theorem ownerTwoProducts_uniform192 (t:Fin 81) (S:IndexEmbeddingData2039) (ok:S.valid 32 34)
    (A B:PackedRectLiteral2039)
    (hWidth:∀i:Fin 32,A.left[i.val]!<1009^162)
    (hRead:∀i:Fin 32,pureEncode192 1009 162 (ownerNatUniform192 t S i)=A.left[i.val]!)
    (hW:Fpack=A.right) (hRight:B.right=A.rem)
    (hA:A.valid 32 81 162 1009) (hB:B.valid 32 81 32 1009) :
    ownerPhysicalUniform192 t S ok*radialW=A.result 32 81 1009 ∧
      B.L 32 32 1009*(ownerPhysicalUniform192 t S ok*radialW)=B.result 32 81 1009 := by
  have hPhysical:=ownerPhysicalRead_uniform192 t S ok A hWidth hRead
  have hRadial:=ownerWRead_uniform192 A hW
  have hp:ownerPhysicalUniform192 t S ok*radialW=A.result 32 81 1009 := by
    rw [hPhysical,hRadial]
    exact A.sound 32 81 162 1009 hA
  have hr:B.R 81 32 1009=A.result 32 81 1009 := by
    unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
    rw [hRight]
  refine ⟨hp,?_⟩
  rw [hp,←hr]
  exact B.sound 32 81 32 1009 hB

/-- Same explicit true pivot+free permutation of original E=81 labels.
Five nonidentity r192 splits, so identity may not be silently substituted. -/
def ownerSplitUniform192 (S:IndexEmbeddingData2039) (ok:S.equivValid 81 81) : Fin 32⊕Fin 49≃Fin 81 := S.sumEquiv (n:=81) (u:=32) (v:=49) ok

def ownerKernelUniform192 (K:Array Nat) : Matrix (Fin 81) (Fin 49) (ZMod 1009) :=
  natRectMatrix 1009 (fun i j=>radixDigit 1009 K[i.val]! j)

theorem ownerPivot_uniform192 (S:IndexEmbeddingData2039) (ok:S.equivValid 81 81) (B:PackedRectLiteral2039)
    (check:∀i j:Fin 32,(B.rem[i.val]!/1009^(S.forward[j.val]!))%1009=(if i=j then 1 else 0)) :
    ∀i j,B.result 32 81 1009 i (ownerSplitUniform192 S ok (.inl j))=if i=j then 1 else 0 := by
  intro i j
  change (((B.rem[i.val]! / 1009^(S.forward[j.val]!))%1009 : Nat):ZMod 1009)=if i=j then 1 else 0
  rw [check i j]
  split <;> simp

theorem ownerKernelPivot_uniform192 (S:IndexEmbeddingData2039) (ok:S.equivValid 81 81)
    (B:PackedRectLiteral2039) (K:Array Nat)
    (check:∀i:Fin 32,∀j:Fin 49,((K[S.forward[i.val]!]! / 1009^j.val)%1009+
        (B.rem[i.val]!/1009^(S.forward[32+j.val]!))%1009)%1009=0) :
    ∀i j,ownerKernelUniform192 K (ownerSplitUniform192 S ok (.inl i)) j =
      -B.result 32 81 1009 i (ownerSplitUniform192 S ok (.inr j)) := by
  intro i j
  change (((K[S.forward[i.val]!]! / 1009^j.val)%1009 : Nat):ZMod 1009)=
    -(((B.rem[i.val]! / 1009^(S.forward[32+j.val]!))%1009 : Nat):ZMod 1009)
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1009)) (check i j)
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  simpa only [ZMod.natCast_mod] using (eq_neg_of_add_eq_zero_left hz)

theorem ownerKernelFree_uniform192 (S:IndexEmbeddingData2039) (ok:S.equivValid 81 81) (K:Array Nat)
    (check:∀i j:Fin 49,(K[S.forward[32+i.val]!]! / 1009^j.val)%1009=(if i=j then 1 else 0)) :
    ∀i j,ownerKernelUniform192 K (ownerSplitUniform192 S ok (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change (((K[S.forward[32+i.val]!]! / 1009^j.val)%1009 : Nat):ZMod 1009)=if i=j then 1 else 0
  rw [check i j]
  split <;> simp

#print axioms ownerPhysicalNat_eq_uniform192
#print axioms ownerPhysicalRead_uniform192
#print axioms ownerTwoProducts_uniform192
#print axioms ownerPivot_uniform192
#print axioms ownerKernelPivot_uniform192
#print axioms ownerKernelFree_uniform192
end
end FACombo.R5.R5ActualR1922039
