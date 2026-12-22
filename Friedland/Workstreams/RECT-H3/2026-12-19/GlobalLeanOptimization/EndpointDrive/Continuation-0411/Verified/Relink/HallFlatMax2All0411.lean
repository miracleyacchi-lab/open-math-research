import HallThresholdFlat0411

namespace RectangularH3.Backwards107
set_option maxRecDepth 10000
private def codebook : ℕ := 0xa00140009005000a00108015005000000140021006c00a00108000004200000000009007a000001080000000000000000000050008401e8021004200000248000000000a001080000042000000000000000000001080000000000000000000000000000000150240000002c8000000000000000000004200000000000000000000000000000000000000000000000000000000000000000140028004200a00140000004200000000028005e00000140000000000000000000005000000000000000000000000000000000a00108000004200000000000000000000140000000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009005000000140000000000000000000005000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def lift5 (d : Fin 3) : Fin 5 := ⟨d.val,by have:=d.isLt;omega⟩

private def code (d1 d2 d3 d4 d5 : Fin 3) : ℕ :=
  Nat.shiftRight codebook (15*(((((d1.val*3+d2.val)*3+d3.val)*3+d4.val)*3+d5.val))) % 32768

private theorem verified : (List.ofFn fun d1 : Fin 3 => (List.ofFn fun d2 : Fin 3 => (List.ofFn fun d3 : Fin 3 => (List.ofFn fun d4 : Fin 3 => (List.ofFn fun d5 : Fin 3 => flatPrefixCheck0411 2 (lift5 d1) (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) (code d1 d2 d3 d4 d5)).all id).all id).all id).all id).all id = true := by decide +kernel

private theorem checked (d1 d2 d3 d4 d5 : Fin 3) :
    9≤widthPrefixSum0411 2 (lift5 d1) (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5) →
    widthPrefixSum0411 2 (lift5 d1) (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)≤13 →
    combinedCheck0411 (widthVector0411 2 (lift5 d1) (lift5 d2) (lift5 d3) (lift5 d4) (lift5 d5)) (code d1 d2 d3 d4 d5)=true :=
  flat_prefix_sound0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (verified) d1) d2) d3) d4) d5)

theorem hall_max_2all_0411 (d1 d2 d3 d4 d5 : Fin 5) (h1 : d1.val≤2) (h2 : d2.val≤2) (h3 : d3.val≤2) (h4 : d4.val≤2) (h5 : d5.val≤2)
    (hl : 9≤widthPrefixSum0411 2 d1 d2 d3 d4 d5)
    (hu : widthPrefixSum0411 2 d1 d2 d3 d4 d5≤13) :
    ∃ c, combinedCheck0411 (widthVector0411 2 d1 d2 d3 d4 d5) c=true := by
  let u1 : Fin 3 := ⟨d1.val,by omega⟩
  have e1 : lift5 u1=d1 := Fin.ext rfl
  let u2 : Fin 3 := ⟨d2.val,by omega⟩
  have e2 : lift5 u2=d2 := Fin.ext rfl
  let u3 : Fin 3 := ⟨d3.val,by omega⟩
  have e3 : lift5 u3=d3 := Fin.ext rfl
  let u4 : Fin 3 := ⟨d4.val,by omega⟩
  have e4 : lift5 u4=d4 := Fin.ext rfl
  let u5 : Fin 3 := ⟨d5.val,by omega⟩
  have e5 : lift5 u5=d5 := Fin.ext rfl
  have h := checked u1 u2 u3 u4 u5
  simp only [e1, e2, e3, e4, e5] at h
  exact ⟨code u1 u2 u3 u4 u5,h hl hu⟩

#print axioms hall_max_2all_0411
end RectangularH3.Backwards107
