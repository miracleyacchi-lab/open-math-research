import R5ActualR207PureCellData2039
namespace FACombo.R5.R5ActualR2072039
theorem cellBackwardInverse000 : ∀j:Fin 24,cellForward[cellBackward[(0+j.val)]!]! = (0+j.val) := by decide +kernel
theorem cellBackwardInverse024 : ∀j:Fin 24,cellForward[cellBackward[(24+j.val)]!]! = (24+j.val) := by decide +kernel
theorem cellBackwardInverse048 : ∀j:Fin 24,cellForward[cellBackward[(48+j.val)]!]! = (48+j.val) := by decide +kernel
theorem cellBackwardInverse072 : ∀j:Fin 24,cellForward[cellBackward[(72+j.val)]!]! = (72+j.val) := by decide +kernel
theorem cellBackwardInverse096 : ∀j:Fin 24,cellForward[cellBackward[(96+j.val)]!]! = (96+j.val) := by decide +kernel
theorem cellBackwardInverse120 : ∀j:Fin 24,cellForward[cellBackward[(120+j.val)]!]! = (120+j.val) := by decide +kernel
theorem cellBackwardInverse144 : ∀j:Fin 24,cellForward[cellBackward[(144+j.val)]!]! = (144+j.val) := by decide +kernel
theorem cellBackwardInverse168 : ∀j:Fin 24,cellForward[cellBackward[(168+j.val)]!]! = (168+j.val) := by decide +kernel
theorem cellBackwardInverse192 : ∀j:Fin 24,cellForward[cellBackward[(192+j.val)]!]! = (192+j.val) := by decide +kernel
theorem cellBackwardInverse216 : ∀j:Fin 24,cellForward[cellBackward[(216+j.val)]!]! = (216+j.val) := by decide +kernel
theorem cellBackwardInverse240 : ∀j:Fin 24,cellForward[cellBackward[(240+j.val)]!]! = (240+j.val) := by decide +kernel
theorem cellBackwardInverse264 : ∀j:Fin 9,cellForward[cellBackward[(264+j.val)]!]! = (264+j.val) := by decide +kernel
theorem cellBackwardInverse (i:Fin 273) : cellForward[cellBackward[i.val]!]! = i.val := by
  by_cases hr:i.val<24
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 0 24 i.val cellBackwardInverse000 (by omega) hr
  by_cases hr:i.val<48
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 24 24 i.val cellBackwardInverse024 (by omega) hr
  by_cases hr:i.val<72
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 48 24 i.val cellBackwardInverse048 (by omega) hr
  by_cases hr:i.val<96
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 72 24 i.val cellBackwardInverse072 (by omega) hr
  by_cases hr:i.val<120
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 96 24 i.val cellBackwardInverse096 (by omega) hr
  by_cases hr:i.val<144
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 120 24 i.val cellBackwardInverse120 (by omega) hr
  by_cases hr:i.val<168
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 144 24 i.val cellBackwardInverse144 (by omega) hr
  by_cases hr:i.val<192
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 168 24 i.val cellBackwardInverse168 (by omega) hr
  by_cases hr:i.val<216
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 192 24 i.val cellBackwardInverse192 (by omega) hr
  by_cases hr:i.val<240
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 216 24 i.val cellBackwardInverse216 (by omega) hr
  by_cases hr:i.val<264
  · exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 240 24 i.val cellBackwardInverse240 (by omega) hr
  exact readNatChunk207 (fun v=>cellForward[cellBackward[v]!]! = v) 264 9 i.val cellBackwardInverse264 (by omega) i.isLt
#print axioms cellBackwardInverse
end FACombo.R5.R5ActualR2072039

