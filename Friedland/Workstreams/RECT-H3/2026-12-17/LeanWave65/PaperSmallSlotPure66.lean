import PaperSmallSlotGuard65
namespace RectangularH3.Paper.SmallSeam
def axisAt (i : Fin 6) (r : Nat) : ℂ := if i.val=r then 1 else 0
theorem markedPoint_pure (i : Fin 6) (k : JS) :
    markedPoint i k=axisAt i ((idx k).val/6)*axisAt i ((idx k).val%6) := by
  rw [markedRow]
  change ((rawBase36 (idx (Sum.inl (Fin.castAdd 20 i))) (idx k) : ℤ) : ℂ)=_
  have hi : (idx (Sum.inl (Fin.castAdd 20 i))).val=i.val := rfl
  have hb : i.val<26 := by omega
  rw [rawBase36,hi,if_pos hb]
  simp [axisAt,x,y,coord,i.isLt]

def scalarRow (k : JS) : Fin 6 := ⟨(idx k).val/6,by have := (idx k).isLt;omega⟩
def scalarCol (k : JS) : Fin 6 := ⟨(idx k).val%6,Nat.mod_lt _ (by decide)⟩

theorem liveCore_is_pure (v : Moves) (i : Fin 26) :
    ∃ f g : Fin 6 → ℂ, ∀ k, (liveBasis v).row (Sum.inl i) k=f (scalarRow k)*g (scalarCol k) := by
  refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
  · intro a
    refine ⟨fun r => axisAt a r.val,fun r => axisAt a r.val,fun k => ?_⟩
    simpa [liveBasis,scalarRow,scalarCol,markedRow,Matrix.row] using markedPoint_pure a k
  · intro j
    refine ⟨fun r => coordX j r.val+dx (v j) r.val,
      fun r => coordY j r.val+dy (v j) r.val,fun k => ?_⟩
    simpa [liveBasis,scalarRow,scalarCol,Matrix.row] using movedPoint_pure j (v j) k
#print axioms liveCore_is_pure
end RectangularH3.Paper.SmallSeam
