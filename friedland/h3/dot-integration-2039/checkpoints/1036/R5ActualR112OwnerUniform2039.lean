import R5ActualR112Radial2039
import FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039
import FAR5ActualSelectedArmNatReadGenericV22039
import FAR5OriginalArmNatReadGeneric2039

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5.R5ActualR1122039
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨prime112⟩

/-- Same explicit typed arm-index embedding as ACTUAL r207 Owner000 V4.
One symbolic theorem for every original r112 owner, not nineteen
independent geometric proofs. All finite input checks remain parameters. -/
def ownerSelectionUniform112 (S : IndexEmbeddingData2039) (ok:S.valid 24 26) : Fin 24↪Arm 13 13 :=
  (S.embedding 24 26 ok).trans ((finSumFinEquiv : (Fin 13 ⊕ Fin 13) ≃ Fin 26).symm.toEmbedding)

def ownerNatUniform112 (t:Fin 57) (S:IndexEmbeddingData2039) : Fin 24→Fin 114→Nat :=
  originalArmNat2039 1009 13 (fun i=>(Xrows[t.val]!)[i]!) (fun j=>(Yrows[t.val]!)[j]!)
    (fun i=>S.forward[i.val]!) (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)

def ownerPhysicalUniform112 (t:Fin 57) (S:IndexEmbeddingData2039) (ok:S.valid 24 26) :=
  selectedArmTable2039 radialChart (markData.active t) (ownerSelectionUniform112 S ok)

theorem ownerPhysicalNat_eq_uniform112 (t:Fin 57) (S:IndexEmbeddingData2039) (ok:S.valid 24 26) :
    ownerPhysicalUniform112 t S ok=natRectMatrix 1009 (ownerNatUniform112 t S) := by
  let X : Nat→Nat:=fun i=>(Xrows[t.val]!)[i]!
  let Y : Nat→Nat:=fun j=>(Yrows[t.val]!)[j]!
  have selRead (i:Fin 24) : (finSumFinEquiv (ownerSelectionUniform112 S ok i)).val=S.forward[i.val]! := by
    let J : Fin 13⊕Fin 13≃Fin 26:=finSumFinEquiv
    change (J (J.symm (S.embedding 24 26 ok i))).val=(S.embedding 24 26 ok i).val
    exact congrArg (fun z : Fin 26 => z.val) (J.apply_symm_apply (S.embedding 24 26 ok i))
  exact active_selected_armNat_read2039 (p:=1009) markData t X Y
    (fun _=>rfl) (fun _=>rfl) (ownerSelectionUniform112 S ok)
    (fun i=>S.forward[i.val]!) (fun j=>cellForward[j.val]!%13) (fun j=>cellForward[j.val]!/13)
    selRead (fun _=>rfl) (fun _=>rfl)

theorem ownerPhysicalRead_uniform112 (t:Fin 57) (S:IndexEmbeddingData2039) (ok:S.valid 24 26)
    (A:PackedRectLiteral2039)
    (hWidth:∀i:Fin 24,A.left[i.val]!<1009^114)
    (hRead:∀i:Fin 24,pureEncode112 1009 114 (ownerNatUniform112 t S i)=A.left[i.val]!) :
    ownerPhysicalUniform112 t S ok=A.L 24 114 1009 := by
  rw [ownerPhysicalNat_eq_uniform112]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · exact hWidth
  · intro i
    rw [←pureEncode_eq]
    exact hRead i

theorem ownerWRead_uniform112 (A:PackedRectLiteral2039) (hPack:Fpack=A.right) :
    radialW=A.R 57 114 1009 := by
  unfold radialW PackedRectLiteral2039.R
  rw [hPack]

/-- Actual two packed products, once symbolically connected. At GF1009
same RREF is the original dedicated A, no extra P4 transpose-kernel A.
No rank premise, every per-owner literal product remains explicitly checked. -/
theorem ownerTwoProducts_uniform112 (t:Fin 57) (S:IndexEmbeddingData2039) (ok:S.valid 24 26)
    (A B:PackedRectLiteral2039)
    (hWidth:∀i:Fin 24,A.left[i.val]!<1009^114)
    (hRead:∀i:Fin 24,pureEncode112 1009 114 (ownerNatUniform112 t S i)=A.left[i.val]!)
    (hW:Fpack=A.right) (hRight:B.right=A.rem)
    (hA:A.valid 24 57 114 1009) (hB:B.valid 24 57 24 1009) :
    ownerPhysicalUniform112 t S ok*radialW=A.result 24 57 1009 ∧
      B.L 24 24 1009*(ownerPhysicalUniform112 t S ok*radialW)=B.result 24 57 1009 := by
  have hPhysical:=ownerPhysicalRead_uniform112 t S ok A hWidth hRead
  have hRadial:=ownerWRead_uniform112 A hW
  have hp:ownerPhysicalUniform112 t S ok*radialW=A.result 24 57 1009 := by
    rw [hPhysical,hRadial]
    exact A.sound 24 57 114 1009 hA
  have hr:B.R 57 24 1009=A.result 24 57 1009 := by
    unfold PackedRectLiteral2039.R PackedRectLiteral2039.result
    rw [hRight]
  refine ⟨hp,?_⟩
  rw [hp,←hr]
  exact B.sound 24 57 24 1009 hB

/-- Same explicit true pivot+free permutation of original E=57 labels.
Actual r112 splits are supplied from the fixed original certificate; no identity assumed. -/
def ownerSplitUniform112 (S:IndexEmbeddingData2039) (ok:S.equivValid 57 57) : Fin 24⊕Fin 33≃Fin 57 := S.sumEquiv (n:=57) (u:=24) (v:=33) ok

def ownerKernelUniform112 (K:Array Nat) : Matrix (Fin 57) (Fin 33) (ZMod 1009) :=
  natRectMatrix 1009 (fun i j=>radixDigit 1009 K[i.val]! j)

theorem ownerPivot_uniform112 (S:IndexEmbeddingData2039) (ok:S.equivValid 57 57) (B:PackedRectLiteral2039)
    (check:∀i j:Fin 24,(B.rem[i.val]!/1009^(S.forward[j.val]!))%1009=(if i=j then 1 else 0)) :
    ∀i j,B.result 24 57 1009 i (ownerSplitUniform112 S ok (.inl j))=if i=j then 1 else 0 := by
  intro i j
  change (((B.rem[i.val]! / 1009^(S.forward[j.val]!))%1009 : Nat):ZMod 1009)=if i=j then 1 else 0
  rw [check i j]
  split <;> simp

theorem ownerKernelPivot_uniform112 (S:IndexEmbeddingData2039) (ok:S.equivValid 57 57)
    (B:PackedRectLiteral2039) (K:Array Nat)
    (check:∀i:Fin 24,∀j:Fin 33,((K[S.forward[i.val]!]! / 1009^j.val)%1009+
        (B.rem[i.val]!/1009^(S.forward[24+j.val]!))%1009)%1009=0) :
    ∀i j,ownerKernelUniform112 K (ownerSplitUniform112 S ok (.inl i)) j =
      -B.result 24 57 1009 i (ownerSplitUniform112 S ok (.inr j)) := by
  intro i j
  change (((K[S.forward[i.val]!]! / 1009^j.val)%1009 : Nat):ZMod 1009)=
    -(((B.rem[i.val]! / 1009^(S.forward[24+j.val]!))%1009 : Nat):ZMod 1009)
  have hz:=congrArg (fun v:Nat=>(v:ZMod 1009)) (check i j)
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hz
  simpa only [ZMod.natCast_mod] using (eq_neg_of_add_eq_zero_left hz)

theorem ownerKernelFree_uniform112 (S:IndexEmbeddingData2039) (ok:S.equivValid 57 57) (K:Array Nat)
    (check:∀i j:Fin 33,(K[S.forward[24+i.val]!]! / 1009^j.val)%1009=(if i=j then 1 else 0)) :
    ∀i j,ownerKernelUniform112 K (ownerSplitUniform112 S ok (.inr i)) j=if i=j then 1 else 0 := by
  intro i j
  change (((K[S.forward[24+i.val]!]! / 1009^j.val)%1009 : Nat):ZMod 1009)=if i=j then 1 else 0
  rw [check i j]
  split <;> simp

#print axioms ownerPhysicalNat_eq_uniform112
#print axioms ownerPhysicalRead_uniform112
#print axioms ownerTwoProducts_uniform112
#print axioms ownerPivot_uniform112
#print axioms ownerKernelPivot_uniform112
#print axioms ownerKernelFree_uniform112
end
end FACombo.R5.R5ActualR1122039
