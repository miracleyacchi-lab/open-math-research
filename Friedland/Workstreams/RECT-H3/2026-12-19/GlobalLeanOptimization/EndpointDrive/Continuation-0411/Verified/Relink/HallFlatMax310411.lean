import HallThresholdFlat0411

namespace RectangularH3.Backwards107
set_option maxRecDepth 10000
private def codebook : ℕ := 0x90000000000180090000008402080090006008400180090000000000180090000000c010800f00b200d801080030088000c004800f000001100188009000600e40208021006200840208021000600240208000001201d400180090012003c010801b0012000c01080000012003c000000000000000004800f00000024010800f00060104010800900060024007800f0000000c014000f0012008401080030072008401400280012003c0140000004200a00208021008200840140021004200a00178000001e00a000000000042000c010800f002a000c0108000001200bc0000000001e00000000000000000240208009000600a00140009006200a002080490006002401c8000000600bc0108003004200a00140021005e00a00140000001200840000000008200840208021004200a00178000008200a000000000082000000000000006000c0108000001200a000000000082000000000000000000000000000006002400480030006002400480030006002401c80000006002400000000012003c004801a0012003c01080000012008400000000006000000000000012002401c8000001e00a000000000092000000000000000000000000000012003c0000000001e00000000000000000000000000000000000000000
private def lift5 (d : Fin 4) : Fin 5 := ⟨d.val,by have:=d.isLt;omega⟩

private def code (d2 d3 d4 d5 : Fin 4) : ℕ :=
  Nat.shiftRight codebook (15*((((d2.val*4+d3.val)*4+d4.val)*4+d5.val))) % 32768

private theorem verified : (List.ofFn fun d2 : Fin 4 => (List.ofFn fun d3 : Fin 4 => (List.ofFn fun d4 : Fin 4 => (List.ofFn fun d5 : Fin 4 => flatPrefixCheck0411 3 1 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) (code d2 d3 d4 d5)).all id).all id).all id).all id = true := by decide +kernel

private theorem checked (d2 d3 d4 d5 : Fin 4) :
    9≤widthPrefixSum0411 3 1 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) →
    widthPrefixSum0411 3 1 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)≤13 →
    combinedCheck0411 (widthVector0411 3 1 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)) (code d2 d3 d4 d5)=true :=
  flat_prefix_sound0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (verified) d2) d3) d4) d5)

theorem hall_max_31_0411 (d2 d3 d4 d5 : Fin 5) (h2 : d2.val≤3) (h3 : d3.val≤3) (h4 : d4.val≤3) (h5 : d5.val≤3)
    (hl : 9≤widthPrefixSum0411 3 1 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 3 1 d2 d3 d4 d5≤13) :
    ∃ c, combinedCheck0411 (widthVector0411 3 1 d2 d3 d4 d5) c=true := by
  let u2 : Fin 4 := ⟨d2.val,by omega⟩
  have e2 : lift5 u2=d2 := Fin.ext rfl
  let u3 : Fin 4 := ⟨d3.val,by omega⟩
  have e3 : lift5 u3=d3 := Fin.ext rfl
  let u4 : Fin 4 := ⟨d4.val,by omega⟩
  have e4 : lift5 u4=d4 := Fin.ext rfl
  let u5 : Fin 4 := ⟨d5.val,by omega⟩
  have e5 : lift5 u5=d5 := Fin.ext rfl
  have h := checked u2 u3 u4 u5
  simp only [e2, e3, e4, e5] at h
  exact ⟨code u2 u3 u4 u5,h hl hu⟩

#print axioms hall_max_31_0411
end RectangularH3.Backwards107
