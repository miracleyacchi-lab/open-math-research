import PairedInputA18B103C187
import PairedCatalogRaw189

namespace RectangularH3.SmallWide.Paired186.InputA18B103C187
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section
def candidate (e : ℕ) : Fin 18 :=
  ⟨(#[0,0,0,7121453984059539456,7143501829211426575,7143501829211426575,7143501829211426575,14285778778136637199,14287003658422853150,14287003658422853150,14287003658422853150,21430437438729489950,21430505487634279725,21430505487634279725,21430505487634279725,28574003536350995757,28574007316845706300,28574007316845706300,28574007316845706300,35717508936029648956,35717509146057132875,35717509146057132875,35717509146057132875,42861010963600365899,42861010975268559450,42861010975268559450,42861010975268559450,50004512803831753050,50004512804479986025,50004512804479986025,50004512804479986025,57148014633655399657,57148014633691412600,57148014633691412600,57148014633691412600,64291516462900838456,64291516462902839175,64291516462902839175,64291516462902839175,71435018292114154599,71435018292114265750,71435018292114265750,71435018292114265750,78578520121325686150,78578520121325692325,78578520121325692325,78578520121325692325,85722021950537118557,85722021950537118900,85722021950537118900,85722021950537118900,92865523779748545456,92865523779748545475,92865523779748545475,92865523779748545475,100009025608959972049,100009025608959972050,100009025608959972050,100009025608959972050,107152527438171398625,107152527438171398625,107152527438171398625,113899168054648857057,114296029267382825200,114296029267382825200,114296029267382825200,121417483251442364656,121439531096594251775,121439531096594251775,121439531096594251775,20822964865671167] : Array ℕ)[e/16]! / 18^(e%16) % 18,Nat.mod_lt _ (by decide)⟩
def terminal (i : Fin 18) : Option (CoreBand 103 mass next coreWidth tailWidth) :=
  match i.val with
  | 0 => some (⟨0, 39, 22, 22, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 1 => some (⟨1, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 2 => some (⟨2, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 3 => some (⟨3, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 4 => some (⟨4, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 5 => some (⟨5, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 6 => some (⟨6, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 7 => some (⟨7, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 8 => some (⟨8, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 9 => some (⟨9, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 10 => some (⟨10, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 11 => some (⟨11, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 12 => some (⟨12, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 13 => some (⟨13, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 14 => some (⟨14, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 15 => some (⟨15, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 16 => some (⟨16, 39, 23, 23, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 17 => some (⟨17, 40, 22, 22, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | _ => none

def rawBands : CatalogRawBands 103 mass next coreWidth tailWidth :=
  ⟨start,paint,candidate,leading,terminal,tail,tailBound⟩
end
end RectangularH3.SmallWide.Paired186.InputA18B103C187
