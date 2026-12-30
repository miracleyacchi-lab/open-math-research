import R5ActualR192PureCellData2039
namespace FACombo.R5.R5ActualR1922039
def cellRowForwardInverse000 (i:Fin 24) : Fin 273:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse000 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse000 i).val]!]! = (cellRowForwardInverse000 i).val := by decide +kernel
def cellRowForwardInverse024 (i:Fin 24) : Fin 273:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse024 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse024 i).val]!]! = (cellRowForwardInverse024 i).val := by decide +kernel
def cellRowForwardInverse048 (i:Fin 24) : Fin 273:=⟨48+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse048 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse048 i).val]!]! = (cellRowForwardInverse048 i).val := by decide +kernel
def cellRowForwardInverse072 (i:Fin 24) : Fin 273:=⟨72+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse072 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse072 i).val]!]! = (cellRowForwardInverse072 i).val := by decide +kernel
def cellRowForwardInverse096 (i:Fin 24) : Fin 273:=⟨96+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse096 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse096 i).val]!]! = (cellRowForwardInverse096 i).val := by decide +kernel
def cellRowForwardInverse120 (i:Fin 24) : Fin 273:=⟨120+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse120 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse120 i).val]!]! = (cellRowForwardInverse120 i).val := by decide +kernel
def cellRowForwardInverse144 (i:Fin 24) : Fin 273:=⟨144+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse144 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse144 i).val]!]! = (cellRowForwardInverse144 i).val := by decide +kernel
def cellRowForwardInverse168 (i:Fin 24) : Fin 273:=⟨168+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse168 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse168 i).val]!]! = (cellRowForwardInverse168 i).val := by decide +kernel
def cellRowForwardInverse192 (i:Fin 24) : Fin 273:=⟨192+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse192 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse192 i).val]!]! = (cellRowForwardInverse192 i).val := by decide +kernel
def cellRowForwardInverse216 (i:Fin 24) : Fin 273:=⟨216+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse216 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse216 i).val]!]! = (cellRowForwardInverse216 i).val := by decide +kernel
def cellRowForwardInverse240 (i:Fin 24) : Fin 273:=⟨240+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse240 : ∀i:Fin 24,cellBackward[cellForward[(cellRowForwardInverse240 i).val]!]! = (cellRowForwardInverse240 i).val := by decide +kernel
def cellRowForwardInverse264 (i:Fin 9) : Fin 273:=⟨264+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardInverse264 : ∀i:Fin 9,cellBackward[cellForward[(cellRowForwardInverse264 i).val]!]! = (cellRowForwardInverse264 i).val := by decide +kernel
theorem cellForwardInverse (i:Fin 273) : cellBackward[cellForward[i.val]!]! = i.val := by
  by_cases hr:i.val<24
  · let j:Fin 24:=⟨i.val-0,by omega⟩
    have he:cellRowForwardInverse000 j=i:=Fin.ext (by dsimp [cellRowForwardInverse000,j];omega)
    simpa only [he] using cellForwardInverse000 j
  by_cases hr:i.val<48
  · let j:Fin 24:=⟨i.val-24,by omega⟩
    have he:cellRowForwardInverse024 j=i:=Fin.ext (by dsimp [cellRowForwardInverse024,j];omega)
    simpa only [he] using cellForwardInverse024 j
  by_cases hr:i.val<72
  · let j:Fin 24:=⟨i.val-48,by omega⟩
    have he:cellRowForwardInverse048 j=i:=Fin.ext (by dsimp [cellRowForwardInverse048,j];omega)
    simpa only [he] using cellForwardInverse048 j
  by_cases hr:i.val<96
  · let j:Fin 24:=⟨i.val-72,by omega⟩
    have he:cellRowForwardInverse072 j=i:=Fin.ext (by dsimp [cellRowForwardInverse072,j];omega)
    simpa only [he] using cellForwardInverse072 j
  by_cases hr:i.val<120
  · let j:Fin 24:=⟨i.val-96,by omega⟩
    have he:cellRowForwardInverse096 j=i:=Fin.ext (by dsimp [cellRowForwardInverse096,j];omega)
    simpa only [he] using cellForwardInverse096 j
  by_cases hr:i.val<144
  · let j:Fin 24:=⟨i.val-120,by omega⟩
    have he:cellRowForwardInverse120 j=i:=Fin.ext (by dsimp [cellRowForwardInverse120,j];omega)
    simpa only [he] using cellForwardInverse120 j
  by_cases hr:i.val<168
  · let j:Fin 24:=⟨i.val-144,by omega⟩
    have he:cellRowForwardInverse144 j=i:=Fin.ext (by dsimp [cellRowForwardInverse144,j];omega)
    simpa only [he] using cellForwardInverse144 j
  by_cases hr:i.val<192
  · let j:Fin 24:=⟨i.val-168,by omega⟩
    have he:cellRowForwardInverse168 j=i:=Fin.ext (by dsimp [cellRowForwardInverse168,j];omega)
    simpa only [he] using cellForwardInverse168 j
  by_cases hr:i.val<216
  · let j:Fin 24:=⟨i.val-192,by omega⟩
    have he:cellRowForwardInverse192 j=i:=Fin.ext (by dsimp [cellRowForwardInverse192,j];omega)
    simpa only [he] using cellForwardInverse192 j
  by_cases hr:i.val<240
  · let j:Fin 24:=⟨i.val-216,by omega⟩
    have he:cellRowForwardInverse216 j=i:=Fin.ext (by dsimp [cellRowForwardInverse216,j];omega)
    simpa only [he] using cellForwardInverse216 j
  by_cases hr:i.val<264
  · let j:Fin 24:=⟨i.val-240,by omega⟩
    have he:cellRowForwardInverse240 j=i:=Fin.ext (by dsimp [cellRowForwardInverse240,j];omega)
    simpa only [he] using cellForwardInverse240 j
  let j:Fin 9:=⟨i.val-264,by have h:=i.isLt;omega⟩
  have he:cellRowForwardInverse264 j=i:=Fin.ext (by dsimp [cellRowForwardInverse264,j];omega)
  simpa only [he] using cellForwardInverse264 j
#print axioms cellForwardInverse
end FACombo.R5.R5ActualR1922039

