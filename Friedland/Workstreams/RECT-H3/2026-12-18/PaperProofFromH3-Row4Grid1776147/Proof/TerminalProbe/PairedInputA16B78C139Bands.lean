import PairedInputA16B78C139
import PairedCatalogRaw189

namespace RectangularH3.SmallWide.Paired186.InputA16B78C139
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section
def candidate (e : ℕ) : Fin 16 :=
  ⟨(#[0,0,1224979098644774912,1229782938247303441,1229782938247303441,2459265636519448849,2459565876494606882,2459565876494606882,3689330049743462946,3689348814741910323,3689348814741910323,4919130580176810803,4919131752989213764,4919131752989213764,6148914617935742020,6148914691236517205,6148914691236517205,7378697624902522197,7378697629483820646,7378697629483820646,8608480567444792934,8608480567731124087,8608480567731124087,9838263505960531831,9838263505978427528,9838263505978427528,11068046444224612488,11068046444225730969,11068046444225730969,12297829382472964505,12297829382473034410,12297829382473034410,13527612320720333482,13527612320720337851,13527612320720337851,14757395258967641019,14757395258967641292,14757395258967641292,15987178197214944716,15987178197214944733,15987178197214944733,17216961135462248173,17216961135462248174,17216961135462248174,18446744073709551615,18446744073709551615,1152921504606846975] : Array ℕ)[e/16]! / 16^(e%16) % 16,Nat.mod_lt _ (by decide)⟩
def terminal (i : Fin 16) : Option (CoreBand 78 mass next coreWidth tailWidth) :=
  match i.val with
  | 0 => some (⟨0, 30, 15, 15, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 1 => some (⟨1, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 2 => some (⟨2, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 3 => some (⟨3, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 4 => some (⟨4, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 5 => some (⟨5, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 6 => some (⟨6, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 7 => some (⟨7, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 8 => some (⟨8, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 9 => some (⟨9, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 10 => some (⟨10, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 11 => some (⟨11, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 12 => some (⟨12, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 13 => some (⟨13, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 14 => some (⟨14, 30, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 15 => some (⟨15, 31, 15, 15, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | _ => none

def rawBands : CatalogRawBands 78 mass next coreWidth tailWidth :=
  ⟨start,paint,candidate,leading,terminal,tail,tailBound⟩
end
end RectangularH3.SmallWide.Paired186.InputA16B78C139
