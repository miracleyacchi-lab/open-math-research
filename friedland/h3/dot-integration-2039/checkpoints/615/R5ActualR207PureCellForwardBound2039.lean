import R5ActualR207PureCellData2039
namespace FACombo.R5.R5ActualR2072039
theorem cellForwardBound000 : ∀j:Fin 24,cellForward[(0+j.val)]!<273 := by decide +kernel
theorem cellForwardBound024 : ∀j:Fin 24,cellForward[(24+j.val)]!<273 := by decide +kernel
theorem cellForwardBound048 : ∀j:Fin 24,cellForward[(48+j.val)]!<273 := by decide +kernel
theorem cellForwardBound072 : ∀j:Fin 24,cellForward[(72+j.val)]!<273 := by decide +kernel
theorem cellForwardBound096 : ∀j:Fin 24,cellForward[(96+j.val)]!<273 := by decide +kernel
theorem cellForwardBound120 : ∀j:Fin 24,cellForward[(120+j.val)]!<273 := by decide +kernel
theorem cellForwardBound144 : ∀j:Fin 24,cellForward[(144+j.val)]!<273 := by decide +kernel
theorem cellForwardBound168 : ∀j:Fin 24,cellForward[(168+j.val)]!<273 := by decide +kernel
theorem cellForwardBound192 : ∀j:Fin 24,cellForward[(192+j.val)]!<273 := by decide +kernel
theorem cellForwardBound216 : ∀j:Fin 24,cellForward[(216+j.val)]!<273 := by decide +kernel
theorem cellForwardBound240 : ∀j:Fin 24,cellForward[(240+j.val)]!<273 := by decide +kernel
theorem cellForwardBound264 : ∀j:Fin 9,cellForward[(264+j.val)]!<273 := by decide +kernel
theorem cellForwardBound (i:Fin 273) : cellForward[i.val]!<273 := by
  by_cases hr:i.val<24
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 0 24 i.val cellForwardBound000 (by omega) hr
  by_cases hr:i.val<48
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 24 24 i.val cellForwardBound024 (by omega) hr
  by_cases hr:i.val<72
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 48 24 i.val cellForwardBound048 (by omega) hr
  by_cases hr:i.val<96
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 72 24 i.val cellForwardBound072 (by omega) hr
  by_cases hr:i.val<120
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 96 24 i.val cellForwardBound096 (by omega) hr
  by_cases hr:i.val<144
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 120 24 i.val cellForwardBound120 (by omega) hr
  by_cases hr:i.val<168
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 144 24 i.val cellForwardBound144 (by omega) hr
  by_cases hr:i.val<192
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 168 24 i.val cellForwardBound168 (by omega) hr
  by_cases hr:i.val<216
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 192 24 i.val cellForwardBound192 (by omega) hr
  by_cases hr:i.val<240
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 216 24 i.val cellForwardBound216 (by omega) hr
  by_cases hr:i.val<264
  · exact readNatChunk207 (fun v=>cellForward[v]!<273) 240 24 i.val cellForwardBound240 (by omega) hr
  exact readNatChunk207 (fun v=>cellForward[v]!<273) 264 9 i.val cellForwardBound264 (by omega) i.isLt
#print axioms cellForwardBound
end FACombo.R5.R5ActualR2072039

