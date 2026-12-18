import PairedCatalogDecoder189
import PairedCatalogBankArithmetic189
import PairedCatalogAdapters189

/-! Turn a certified receipt's integer data into one actual bank. This
constructor uses the same fixed aligned tail frame in both the matrix
and the nested row. There is no chart choice per column. -/
namespace RectangularH3.SmallWide.Paired186
open RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172 RectangularH3.SmallWide.Split186
noncomputable section

variable {a b r : ℕ} {M W T : Fin a → ℕ} {next : Equiv.Perm (Fin a)}
variable {g o : Fin a} {X : BankSpec}
variable (R : (Σ i, Fin (M i)) ≃ Fin r)

abbrev CatalogBankOK (o g : Fin a) (X : BankSpec) :=
    BankOK r b (M o) (M (next o)) (M g) (M o-(b-M (next o))) X

theorem catalog_frozen_receiver (h : CatalogBankOK (r:=r) (b:=b) (M:=M) (next:=next) o g X)
    (start : ℕ) (label : ∀ j : Fin (M g), (lab R g j).val=start+j.val)
    (hs : X.receiverStart=start) : (frozenLabels h).receiver=lab R g := by
  ext j : 1
  apply Fin.ext
  change X.receiverStart+j.val=(lab R g j).val
  rw [label,hs]

theorem catalog_frozen_donor (h : CatalogBankOK (r:=r) (b:=b) (M:=M) (next:=next) o g X)
    (start : ℕ) (label : ∀ j : Fin (M o), (lab R o j).val=start+j.val)
    (hs : X.donorStart=start) : (frozenLabels h).donor=lab R o := by
  ext j : 1
  apply Fin.ext
  change X.donorStart+j.val=(lab R o j).val
  rw [label,hs]

theorem catalog_frozen_successor (h : CatalogBankOK (r:=r) (b:=b) (M:=M) (next:=next) o g X)
    (start : ℕ) (label : ∀ j : Fin (M (next o)), (lab R (next o) j).val=start+j.val)
    (hs : X.successorStart=start) : (frozenLabels h).successor=lab R (next o) := by
  ext j : 1
  apply Fin.ext
  change X.successorStart+j.val=(lab R (next o) j).val
  rw [label,hs]

def catalogBankBuild (fits : ∀ g, M g ≤ b) (overlap : ∀ g i, b-M i ≤ M g)
    (h : CatalogBankOK (r:=r) (b:=b) (M:=M) (next:=next) o g X)
    (hf : W o+T o≤M o) (hc : M o-(b-M (next o))≤W o) (hne : next o ≠ g)
    (start : ℕ) (label : ∀ j : Fin (M g), (lab R g j).val=start+j.val)
    (hs : X.receiverStart=start)
    (p : List ℕ) (hp : p.length=b-M g) (hn : p.Nodup)
    (hb : p.all (fun j => j<b-M g)=true) :
    CatalogBank R next (catalogFrames fits overlap g) g where
  donor := o
  spec := X
  ok := h
  frame := catalogBankTailFrame (W:=W) (T:=T) (next:=next) o (overlap o (next o)) hf hc
  order := bankReceiptOrder h p hp hn hb
  receiver := catalog_frozen_receiver R h start label hs
  disjoint := catalogFrames_disjoint fits overlap g (next o) hne

#print axioms catalog_frozen_receiver
#print axioms catalog_frozen_donor
#print axioms catalog_frozen_successor
#print axioms catalogBankBuild
end
end RectangularH3.SmallWide.Paired186
