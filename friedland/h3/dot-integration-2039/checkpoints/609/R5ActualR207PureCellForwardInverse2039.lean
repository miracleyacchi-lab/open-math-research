import R5ActualR207PureCellData2039
namespace FACombo.R5.R5ActualR2072039
theorem cellForwardInverse000 : ∀j:Fin 24,cellBackward[cellForward[(0+j.val)]!]! = (0+j.val) := by decide +kernel
theorem cellForwardInverse024 : ∀j:Fin 24,cellBackward[cellForward[(24+j.val)]!]! = (24+j.val) := by decide +kernel
theorem cellForwardInverse048 : ∀j:Fin 24,cellBackward[cellForward[(48+j.val)]!]! = (48+j.val) := by decide +kernel
theorem cellForwardInverse072 : ∀j:Fin 24,cellBackward[cellForward[(72+j.val)]!]! = (72+j.val) := by decide +kernel
theorem cellForwardInverse096 : ∀j:Fin 24,cellBackward[cellForward[(96+j.val)]!]! = (96+j.val) := by decide +kernel
theorem cellForwardInverse120 : ∀j:Fin 24,cellBackward[cellForward[(120+j.val)]!]! = (120+j.val) := by decide +kernel
theorem cellForwardInverse144 : ∀j:Fin 24,cellBackward[cellForward[(144+j.val)]!]! = (144+j.val) := by decide +kernel
theorem cellForwardInverse168 : ∀j:Fin 24,cellBackward[cellForward[(168+j.val)]!]! = (168+j.val) := by decide +kernel
theorem cellForwardInverse192 : ∀j:Fin 24,cellBackward[cellForward[(192+j.val)]!]! = (192+j.val) := by decide +kernel
theorem cellForwardInverse216 : ∀j:Fin 24,cellBackward[cellForward[(216+j.val)]!]! = (216+j.val) := by decide +kernel
theorem cellForwardInverse240 : ∀j:Fin 24,cellBackward[cellForward[(240+j.val)]!]! = (240+j.val) := by decide +kernel
theorem cellForwardInverse264 : ∀j:Fin 9,cellBackward[cellForward[(264+j.val)]!]! = (264+j.val) := by decide +kernel
theorem cellForwardInverse (i:Fin 273) : cellBackward[cellForward[i.val]!]! = i.val := by
  by_cases hr:i.val<24
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 0 24 i.val cellForwardInverse000 (by omega) hr
  by_cases hr:i.val<48
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 24 24 i.val cellForwardInverse024 (by omega) hr
  by_cases hr:i.val<72
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 48 24 i.val cellForwardInverse048 (by omega) hr
  by_cases hr:i.val<96
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 72 24 i.val cellForwardInverse072 (by omega) hr
  by_cases hr:i.val<120
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 96 24 i.val cellForwardInverse096 (by omega) hr
  by_cases hr:i.val<144
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 120 24 i.val cellForwardInverse120 (by omega) hr
  by_cases hr:i.val<168
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 144 24 i.val cellForwardInverse144 (by omega) hr
  by_cases hr:i.val<192
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 168 24 i.val cellForwardInverse168 (by omega) hr
  by_cases hr:i.val<216
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 192 24 i.val cellForwardInverse192 (by omega) hr
  by_cases hr:i.val<240
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 216 24 i.val cellForwardInverse216 (by omega) hr
  by_cases hr:i.val<264
  · exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 240 24 i.val cellForwardInverse240 (by omega) hr
  exact readNatChunk207 (fun v=>cellBackward[cellForward[v]!]! = v) 264 9 i.val cellForwardInverse264 (by omega) i.isLt
#print axioms cellForwardInverse
end FACombo.R5.R5ActualR2072039

