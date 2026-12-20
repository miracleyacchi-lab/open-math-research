import CenteredAllWidthsA25
import CenteredAllWidthsA26
import CenteredAllWidthsA27
import CenteredAllWidthsA28
import CenteredAllWidthsA29
import CenteredAllWidthsA30
import CenteredAllWidthsA31
import CenteredAllWidthsA32
import CenteredAllWidthsA33
import CenteredAllWidthsA34
import CenteredAllWidthsA35
import CenteredAllWidthsA36
import CenteredAllWidthsA37
import CenteredAllWidthsA38
import CenteredAllWidthsA39
import CenteredAllWidthsA40
import CenteredAllWidthsA41
import CenteredAllWidthsA42
import CenteredAllWidthsA43
import CenteredAllWidthsA44
import CenteredAllWidthsA45
import CenteredAllWidthsA46
import CenteredAllWidthsA47
namespace RectangularH3.Centered.ResidueGridAudit
def allCheckedRows (a : ℕ) : List (MassBlock a) :=
  if h : a=25 then h.symm ▸ closedRow25 else
  if h : a=26 then h.symm ▸ closedRow26 else
  if h : a=27 then h.symm ▸ closedRow27 else
  if h : a=28 then h.symm ▸ closedRow28 else
  if h : a=29 then h.symm ▸ closedRow29 else
  if h : a=30 then h.symm ▸ closedRow30 else
  if h : a=31 then h.symm ▸ closedRow31 else
  if h : a=32 then h.symm ▸ closedRow32 else
  if h : a=33 then h.symm ▸ closedRow33 else
  if h : a=34 then h.symm ▸ closedRow34 else
  if h : a=35 then h.symm ▸ closedRow35 else
  if h : a=36 then h.symm ▸ closedRow36 else
  if h : a=37 then h.symm ▸ closedRow37 else
  if h : a=38 then h.symm ▸ closedRow38 else
  if h : a=39 then h.symm ▸ closedRow39 else
  if h : a=40 then h.symm ▸ closedRow40 else
  if h : a=41 then h.symm ▸ closedRow41 else
  if h : a=42 then h.symm ▸ closedRow42 else
  if h : a=43 then h.symm ▸ closedRow43 else
  if h : a=44 then h.symm ▸ closedRow44 else
  if h : a=45 then h.symm ▸ closedRow45 else
  if h : a=46 then h.symm ▸ closedRow46 else
  if h : a=47 then h.symm ▸ closedRow47 else
  []
theorem allCheckedRows_cover (a : ℕ) (h₀ : 25≤a) (h₁ : a≤47) :
    massRowCovered a (allCheckedRows a)=true := by
  have h : a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 ∨ a=32 ∨ a=33 ∨ a=34 ∨ a=35 ∨ a=36 ∨ a=37 ∨ a=38 ∨ a=39 ∨ a=40 ∨ a=41 ∨ a=42 ∨ a=43 ∨ a=44 ∨ a=45 ∨ a=46 ∨ a=47 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [allCheckedRows] using closedRow25_check
  · simpa [allCheckedRows] using closedRow26_check
  · simpa [allCheckedRows] using closedRow27_check
  · simpa [allCheckedRows] using closedRow28_check
  · simpa [allCheckedRows] using closedRow29_check
  · simpa [allCheckedRows] using closedRow30_check
  · simpa [allCheckedRows] using closedRow31_check
  · simpa [allCheckedRows] using closedRow32_check
  · simpa [allCheckedRows] using closedRow33_check
  · simpa [allCheckedRows] using closedRow34_check
  · simpa [allCheckedRows] using closedRow35_check
  · simpa [allCheckedRows] using closedRow36_check
  · simpa [allCheckedRows] using closedRow37_check
  · simpa [allCheckedRows] using closedRow38_check
  · simpa [allCheckedRows] using closedRow39_check
  · simpa [allCheckedRows] using closedRow40_check
  · simpa [allCheckedRows] using closedRow41_check
  · simpa [allCheckedRows] using closedRow42_check
  · simpa [allCheckedRows] using closedRow43_check
  · simpa [allCheckedRows] using closedRow44_check
  · simpa [allCheckedRows] using closedRow45_check
  · simpa [allCheckedRows] using closedRow46_check
  · simpa [allCheckedRows] using closedRow47_check
theorem paired_all_mass_final (a b c : ℕ) (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_mass_of_coveredRows allCheckedRows allCheckedRows_cover a b c hd s hs hgs
#print axioms paired_all_mass_final
end RectangularH3.Centered.ResidueGridAudit
