import Seven7717CutP350711
import P35Five1014Actual0812
namespace RectangularH3.Backwards107
theorem five_10_14_p36_actual0812 :
    Strict 5 10 14 ∧ expected 5 10 14=26 ∧
      14=smallRankHigh0225 5 10 26 ∧ scopeAfterSeven77170711 5 10 14 ∧
      Cap scopeAfterSeven77170711 5 10 14 := by
  obtain ⟨hs,hr,ht,hp,hcap⟩ := five_10_14_p35_actual0812
  have hn : ¬seven7717Hit0711 5 10 14 := by
    unfold seven7717Hit0711
    omega
  exact ⟨hs,hr,ht,⟨hp,hcap,hn⟩,fun hu hi=>hcap hu hi.1⟩
#print axioms five_10_14_p36_actual0812
end RectangularH3.Backwards107
