import Noncyclic7914CutP260258
import Band91LiveP260225
namespace RectangularH3.Backwards107
theorem band91_live_p27_0338 :
    Strict 13 13 91 ∧ scopeAfterNoncyclic79140258 13 13 91 ∧
      Cap scopeAfterNoncyclic79140258 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_p26_0225
  have hn : ¬noncyclic7914Hit0258 13 13 91 := by
    rintro ⟨ha,hb,hc'⟩
    omega
  exact ⟨hs,⟨hp,hc,hn⟩,fun hu hnext => hc hu hnext.1⟩
#print axioms band91_live_p27_0338
end RectangularH3.Backwards107
