import R5ActualR192PureCellData2039
namespace FACombo.R5.R5ActualR1922039
def cellRowForwardBound000 (i:Fin 24) : Fin 273:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound000 : ∀i:Fin 24,cellForward[(cellRowForwardBound000 i).val]!<273 := by decide +kernel
def cellRowForwardBound024 (i:Fin 24) : Fin 273:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound024 : ∀i:Fin 24,cellForward[(cellRowForwardBound024 i).val]!<273 := by decide +kernel
def cellRowForwardBound048 (i:Fin 24) : Fin 273:=⟨48+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound048 : ∀i:Fin 24,cellForward[(cellRowForwardBound048 i).val]!<273 := by decide +kernel
def cellRowForwardBound072 (i:Fin 24) : Fin 273:=⟨72+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound072 : ∀i:Fin 24,cellForward[(cellRowForwardBound072 i).val]!<273 := by decide +kernel
def cellRowForwardBound096 (i:Fin 24) : Fin 273:=⟨96+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound096 : ∀i:Fin 24,cellForward[(cellRowForwardBound096 i).val]!<273 := by decide +kernel
def cellRowForwardBound120 (i:Fin 24) : Fin 273:=⟨120+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound120 : ∀i:Fin 24,cellForward[(cellRowForwardBound120 i).val]!<273 := by decide +kernel
def cellRowForwardBound144 (i:Fin 24) : Fin 273:=⟨144+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound144 : ∀i:Fin 24,cellForward[(cellRowForwardBound144 i).val]!<273 := by decide +kernel
def cellRowForwardBound168 (i:Fin 24) : Fin 273:=⟨168+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound168 : ∀i:Fin 24,cellForward[(cellRowForwardBound168 i).val]!<273 := by decide +kernel
def cellRowForwardBound192 (i:Fin 24) : Fin 273:=⟨192+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound192 : ∀i:Fin 24,cellForward[(cellRowForwardBound192 i).val]!<273 := by decide +kernel
def cellRowForwardBound216 (i:Fin 24) : Fin 273:=⟨216+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound216 : ∀i:Fin 24,cellForward[(cellRowForwardBound216 i).val]!<273 := by decide +kernel
def cellRowForwardBound240 (i:Fin 24) : Fin 273:=⟨240+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound240 : ∀i:Fin 24,cellForward[(cellRowForwardBound240 i).val]!<273 := by decide +kernel
def cellRowForwardBound264 (i:Fin 9) : Fin 273:=⟨264+i.val,by have h:=i.isLt;omega⟩
theorem cellForwardBound264 : ∀i:Fin 9,cellForward[(cellRowForwardBound264 i).val]!<273 := by decide +kernel
theorem cellForwardBound (i:Fin 273) : cellForward[i.val]!<273 := by
  by_cases hr:i.val<24
  · let j:Fin 24:=⟨i.val-0,by omega⟩
    have he:cellRowForwardBound000 j=i:=Fin.ext (by dsimp [cellRowForwardBound000,j];omega)
    simpa only [he] using cellForwardBound000 j
  by_cases hr:i.val<48
  · let j:Fin 24:=⟨i.val-24,by omega⟩
    have he:cellRowForwardBound024 j=i:=Fin.ext (by dsimp [cellRowForwardBound024,j];omega)
    simpa only [he] using cellForwardBound024 j
  by_cases hr:i.val<72
  · let j:Fin 24:=⟨i.val-48,by omega⟩
    have he:cellRowForwardBound048 j=i:=Fin.ext (by dsimp [cellRowForwardBound048,j];omega)
    simpa only [he] using cellForwardBound048 j
  by_cases hr:i.val<96
  · let j:Fin 24:=⟨i.val-72,by omega⟩
    have he:cellRowForwardBound072 j=i:=Fin.ext (by dsimp [cellRowForwardBound072,j];omega)
    simpa only [he] using cellForwardBound072 j
  by_cases hr:i.val<120
  · let j:Fin 24:=⟨i.val-96,by omega⟩
    have he:cellRowForwardBound096 j=i:=Fin.ext (by dsimp [cellRowForwardBound096,j];omega)
    simpa only [he] using cellForwardBound096 j
  by_cases hr:i.val<144
  · let j:Fin 24:=⟨i.val-120,by omega⟩
    have he:cellRowForwardBound120 j=i:=Fin.ext (by dsimp [cellRowForwardBound120,j];omega)
    simpa only [he] using cellForwardBound120 j
  by_cases hr:i.val<168
  · let j:Fin 24:=⟨i.val-144,by omega⟩
    have he:cellRowForwardBound144 j=i:=Fin.ext (by dsimp [cellRowForwardBound144,j];omega)
    simpa only [he] using cellForwardBound144 j
  by_cases hr:i.val<192
  · let j:Fin 24:=⟨i.val-168,by omega⟩
    have he:cellRowForwardBound168 j=i:=Fin.ext (by dsimp [cellRowForwardBound168,j];omega)
    simpa only [he] using cellForwardBound168 j
  by_cases hr:i.val<216
  · let j:Fin 24:=⟨i.val-192,by omega⟩
    have he:cellRowForwardBound192 j=i:=Fin.ext (by dsimp [cellRowForwardBound192,j];omega)
    simpa only [he] using cellForwardBound192 j
  by_cases hr:i.val<240
  · let j:Fin 24:=⟨i.val-216,by omega⟩
    have he:cellRowForwardBound216 j=i:=Fin.ext (by dsimp [cellRowForwardBound216,j];omega)
    simpa only [he] using cellForwardBound216 j
  by_cases hr:i.val<264
  · let j:Fin 24:=⟨i.val-240,by omega⟩
    have he:cellRowForwardBound240 j=i:=Fin.ext (by dsimp [cellRowForwardBound240,j];omega)
    simpa only [he] using cellForwardBound240 j
  let j:Fin 9:=⟨i.val-264,by have h:=i.isLt;omega⟩
  have he:cellRowForwardBound264 j=i:=Fin.ext (by dsimp [cellRowForwardBound264,j];omega)
  simpa only [he] using cellForwardBound264 j
#print axioms cellForwardBound
end FACombo.R5.R5ActualR1922039

