import Seven7717CutP350711
import P35Five1216Actual0853
namespace RectangularH3.Backwards107
theorem five_12_16_p36_actual0853 :
    Strict 5 12 16 ∧ expected 5 12 16=31 ∧
      16=smallRankHigh0225 5 12 31 ∧ scopeAfterSeven77170711 5 12 16 ∧
      Cap scopeAfterSeven77170711 5 12 16 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_12_16_p35_actual0853
  have hn : ¬seven7717Hit0711 5 12 16 := by
    unfold seven7717Hit0711
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_12_16_p36_actual0853
end RectangularH3.Backwards107
