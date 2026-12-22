import HallThresholdFlat0411

namespace RectangularH3.Backwards107
set_option maxRecDepth 10000
private def codebook : ℕ := 0x90000000000180090000000c001800900000000000000900000000004800f0000000c017800f0006000c0048009000000000018009000000240108015000600bc01080030006002400480150000003c00180090012003c00a801a0012003c001801a0012002400a800000000000000000f00000000004800f0000000c010800f001e000c004800f00000000004800f0000002401400150006008401400090006002400780150000000c014000f001200840108003004200a001400210012003c0140000001e000c004800f001e0054001801a001e00240108000001e005400000000000000000480090000000c017800900ea00a0017800900b2000c0048009000000240140015000600a00140009006c00a00140021000600240140000000600bc0108003004200a0014001b005e00a00140000001200840000000000600240018015001e00240108000001e00a000000000012000000000000000000c0048003001e000c00480030088000c00480030006000c00480000006002400780090006002400780150006002401080000006002400000000012003c004801b0012003c01400000012008400000000006000000000000012002400a8000001e00540000000001200000000000000000000000000
private def lift5 (d : Fin 4) : Fin 5 := ⟨d.val,by have:=d.isLt;omega⟩

private def code (d2 d3 d4 d5 : Fin 4) : ℕ :=
  Nat.shiftRight codebook (15*((((d2.val*4+d3.val)*4+d4.val)*4+d5.val))) % 32768

private theorem verified : (List.ofFn fun d2 : Fin 4 => (List.ofFn fun d3 : Fin 4 => (List.ofFn fun d4 : Fin 4 => (List.ofFn fun d5 : Fin 4 => flatPrefixCheck0411 3 2 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) (code d2 d3 d4 d5)).all id).all id).all id).all id = true := by decide +kernel

private theorem checked (d2 d3 d4 d5 : Fin 4) :
    9≤widthPrefixSum0411 3 2 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) →
    widthPrefixSum0411 3 2 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)≤13 →
    combinedCheck0411 (widthVector0411 3 2 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)) (code d2 d3 d4 d5)=true :=
  flat_prefix_sound0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (verified) d2) d3) d4) d5)

theorem hall_max_32_0411 (d2 d3 d4 d5 : Fin 5) (h2 : d2.val≤3) (h3 : d3.val≤3) (h4 : d4.val≤3) (h5 : d5.val≤3)
    (hl : 9≤widthPrefixSum0411 3 2 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 3 2 d2 d3 d4 d5≤13) :
    ∃ c, combinedCheck0411 (widthVector0411 3 2 d2 d3 d4 d5) c=true := by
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

#print axioms hall_max_32_0411
end RectangularH3.Backwards107
