import PairedInputA16B81C145
import PairedCatalogRaw189

namespace RectangularH3.SmallWide.Paired186.InputA16B81C145
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired187
noncomputable section
def candidate (e : ℕ) : Fin 16 :=
  ⟨(#[0,0,0,1229782938247303441,1229782938247303441,1229782938247303441,2459565876494606881,2459565876494606882,2459565876494606882,3689348814741910306,3689348814741910323,3689348814741910323,4919131752989213491,4919131752989213764,4919131752989213764,6148914691236512836,6148914691236517205,6148914691236517205,7378697629483750741,7378697629483820646,7378697629483820646,8608480567730005606,8608480567731124087,8608480567731124087,9838263505960531831,9838263505978427528,9838263505978427528,11068046443939399816,11068046444225730969,11068046444225730969,12297829377891735961,12297829382473034410,12297829382473034410,13527612247419562666,13527612320720337851,13527612320720337851,14757394086155238331,14757395258967641292,14757395258967641292,15987159432216497356,15987178197214944733,15987178197214944733,17216660895487090141,17216961135462248174,17216961135462248174,18441940234107023086,18446744073709551615,18446744073709551615,1152921504606846975] : Array ℕ)[e/16]! / 16^(e%16) % 16,Nat.mod_lt _ (by decide)⟩
def terminal (i : Fin 16) : Option (CoreBand 81 mass next coreWidth tailWidth) :=
  match i.val with
  | 0 => some (⟨0, 31, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 1 => some (⟨1, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 2 => some (⟨2, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 3 => some (⟨3, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 4 => some (⟨4, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 5 => some (⟨5, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 6 => some (⟨6, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 7 => some (⟨7, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 8 => some (⟨8, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 9 => some (⟨9, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 10 => some (⟨10, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 11 => some (⟨11, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 12 => some (⟨12, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 13 => some (⟨13, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 14 => some (⟨14, 31, 17, 17, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | 15 => some (⟨15, 32, 16, 16, by decide, by decide, by decide, Or.inr ⟨by decide,by decide⟩⟩)
  | _ => none

def rawBands : CatalogRawBands 81 mass next coreWidth tailWidth :=
  ⟨start,paint,candidate,leading,terminal,tail,tailBound⟩
end
end RectangularH3.SmallWide.Paired186.InputA16B81C145
