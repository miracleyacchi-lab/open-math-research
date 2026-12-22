import HallBool0411

namespace RectangularH3.Backwards107
set_option maxRecDepth 10000
private def codebook : ℕ := 0x40000000000000400040000000004000400400000000000000000000000000000000040000000000004051014000000000110144240000001001044403800000000000000000400000000000040010000000000010010004000000100040048030004001000401000040000000000000400100000000001004001000000100010004805000400400040100004000401000400040000000000000400100040000010211004003400040040004010000400040108090004000000400400040000000

private def code (d3 d4 d5 : Fin 5) : ℕ :=
  Nat.shiftRight codebook (14*(((d3.val*5+d4.val)*5+d5.val))) % 16384

private theorem verified : (List.ofFn fun d3 : Fin 5 => (List.ofFn fun d4 : Fin 5 => (List.ofFn fun d5 : Fin 5 => hallPrefixCheck0411 4 1 2 d3 d4 d5 (code d3 d4 d5)).all id).all id).all id = true := by decide +kernel

private theorem checked (d3 d4 d5 : Fin 5) :
    9≤widthPrefixSum0411 4 1 2 d3 d4 d5 →
    widthPrefixSum0411 4 1 2 d3 d4 d5≤13 →
    HallCertificate0411 (widthVector0411 4 1 2 d3 d4 d5) (code d3 d4 d5) :=
  hall_prefix_check_sound0411 (ofFn_all_true0411 (ofFn_all_true0411 (ofFn_all_true0411 (verified) d3) d4) d5)

theorem hall_split_412_0411 (d3 d4 d5 : Fin 5) 
    (hl : 9≤widthPrefixSum0411 4 1 2 d3 d4 d5)
    (hu : widthPrefixSum0411 4 1 2 d3 d4 d5≤13) :
    ∃ c, HallCertificate0411 (widthVector0411 4 1 2 d3 d4 d5) c := by
  exact ⟨code d3 d4 d5,checked d3 d4 d5 hl hu⟩

#print axioms hall_split_412_0411
end RectangularH3.Backwards107
