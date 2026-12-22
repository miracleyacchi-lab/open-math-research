import HallThresholdFlat0411

namespace RectangularH3.Backwards107
set_option maxRecDepth 10000
private def codebook : ℕ := 0x180090000003c00180090012008400180030012003c00180090000000c0018009001e000c004800f00ea000c001800f001e000c00480000006016400180090006002401080150006000c01080000006002400000000012003c00180090012003c00a80000006003c00000000012000000000000000000c004800f0012003c00a80030012003c004800f0012003c00a8000001e000c004800f001e00540018021001e00240140000001e005400000000042000c010800f002a000c0108000001200a00000000001e000000000000034000c0048000000600840000000002a000000000000000000000000000006002400780030012003c00480090012003c02080000012003c0000000000600240018015001e00240140000001e00a000000000012000000000000006000c0108000001200a00000000008200000000000000000000000000000600240000000002a000000000000000000000000000000000000000000012003c00480030012003c00480000012003c00000000006000000000000012002400a8000001e005400000000012000000000000000000000000000012003c0000000001e00000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000
private def lift5 (d : Fin 4) : Fin 5 := ⟨d.val,by have:=d.isLt;omega⟩

private def code (d2 d3 d4 d5 : Fin 4) : ℕ :=
  Nat.shiftRight codebook (15*((((d2.val*4+d3.val)*4+d4.val)*4+d5.val))) % 32768

private theorem verified : (List.ofFn fun d2 : Fin 4 => (List.ofFn fun d3 : Fin 4 => (List.ofFn fun d4 : Fin 4 => (List.ofFn fun d5 : Fin 4 => flatPrefixCheck0411 3 0 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) (code d2 d3 d4 d5)).all id).all id).all id).all id = true := by decide +kernel

private theorem checked (d2 d3 d4 d5 : Fin 4) :
    9≤widthPrefixSum0411 3 0 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) →
    widthPrefixSum0411 3 0 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)≤13 →
    combinedCheck0411 (widthVector0411 3 0 (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)) (code d2 d3 d4 d5)=true :=
  flat_prefix_sound0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (verified) d2) d3) d4) d5)

theorem hall_max_30_0411 (d2 d3 d4 d5 : Fin 5) (h2 : d2.val≤3) (h3 : d3.val≤3) (h4 : d4.val≤3) (h5 : d5.val≤3)
    (hl : 9≤widthPrefixSum0411 3 0 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 3 0 d2 d3 d4 d5≤13) :
    ∃ c, combinedCheck0411 (widthVector0411 3 0 d2 d3 d4 d5) c=true := by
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

#print axioms hall_max_30_0411
end RectangularH3.Backwards107
