import R5ActualR207PureCellData2039
namespace FACombo.R5.R5ActualR2072039
theorem cellBackwardBound000 : ∀j:Fin 24,cellBackward[(0+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound024 : ∀j:Fin 24,cellBackward[(24+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound048 : ∀j:Fin 24,cellBackward[(48+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound072 : ∀j:Fin 24,cellBackward[(72+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound096 : ∀j:Fin 24,cellBackward[(96+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound120 : ∀j:Fin 24,cellBackward[(120+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound144 : ∀j:Fin 24,cellBackward[(144+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound168 : ∀j:Fin 24,cellBackward[(168+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound192 : ∀j:Fin 24,cellBackward[(192+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound216 : ∀j:Fin 24,cellBackward[(216+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound240 : ∀j:Fin 24,cellBackward[(240+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound264 : ∀j:Fin 9,cellBackward[(264+j.val)]!<273 := by decide +kernel
theorem cellBackwardBound (i:Fin 273) : cellBackward[i.val]!<273 := by
  by_cases hr:i.val<24
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 0 24 i.val cellBackwardBound000 (by omega) hr
  by_cases hr:i.val<48
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 24 24 i.val cellBackwardBound024 (by omega) hr
  by_cases hr:i.val<72
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 48 24 i.val cellBackwardBound048 (by omega) hr
  by_cases hr:i.val<96
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 72 24 i.val cellBackwardBound072 (by omega) hr
  by_cases hr:i.val<120
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 96 24 i.val cellBackwardBound096 (by omega) hr
  by_cases hr:i.val<144
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 120 24 i.val cellBackwardBound120 (by omega) hr
  by_cases hr:i.val<168
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 144 24 i.val cellBackwardBound144 (by omega) hr
  by_cases hr:i.val<192
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 168 24 i.val cellBackwardBound168 (by omega) hr
  by_cases hr:i.val<216
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 192 24 i.val cellBackwardBound192 (by omega) hr
  by_cases hr:i.val<240
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 216 24 i.val cellBackwardBound216 (by omega) hr
  by_cases hr:i.val<264
  · exact readNatChunk207 (fun v=>cellBackward[v]!<273) 240 24 i.val cellBackwardBound240 (by omega) hr
  exact readNatChunk207 (fun v=>cellBackward[v]!<273) 264 9 i.val cellBackwardBound264 (by omega) i.isLt
#print axioms cellBackwardBound
end FACombo.R5.R5ActualR2072039

