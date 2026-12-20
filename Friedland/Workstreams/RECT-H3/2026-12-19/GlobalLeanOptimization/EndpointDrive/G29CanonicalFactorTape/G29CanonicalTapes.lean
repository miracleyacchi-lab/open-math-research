import G29CommonFactorData
import G29CanonicalLowerTape0
import G29CanonicalUpperTape0
import G29CanonicalLowerTape1
import G29CanonicalUpperTape1

namespace RectangularH3.External.G29
noncomputable section

def canonicalLeadingFactors (k : Fin 2) : PackedLeadingFactors :=
  if k = 0 then ⟨canonicalLowerTape0, canonicalUpperTape0⟩
  else ⟨canonicalLowerTape1, canonicalUpperTape1⟩

end
end RectangularH3.External.G29
