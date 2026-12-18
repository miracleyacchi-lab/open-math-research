import NearPairedCases192
import PlainSeven152
import SmallWideStrictPure148
import SmallWideFastCatalog148
import NearSharpCatalog149

/-! Connect the existing row-4 dispatch to exactly the geometry already
proved for these certificate shapes. No assertion is made that the
known kinds exhaust the domain. -/
namespace RectangularH3.SmallWide.Caps148
open RectangularH3.Backwards107 RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Near134

inductive NearReady192 : ℕ → ℕ → ℕ → Prop
  | paired {a b c : ℕ} :
      (a,b,c) ∈ pairedCases192 → NearReady192 a b c
  | plain {a b c : ℕ} :
      (a,b,c) ∈ RectangularH3.SmallWide.plainResiduals152 → NearReady192 a b c
  | selected {n b c : ℕ} (off : Fin (n+1)) :
      selectPure b c = some off → NearReady192 (n+1) b c
  | fast {n b c k : ℕ} {z : ℤ} :
      RectangularH3.SmallWide.CheckedCatalog148.entryOk148 (n,b,c,k,z) →
        NearReady192 (n+1) b c
  | sharp {n b c k : ℕ} {y s : List ℕ} :
      sharpReceipt149 (n,b,c,k,y,s) → NearReady192 (n+1) b c

theorem finiteNear_of_classify192
    (proofs : PairedProofs192)
    (select : ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤599 →
      c+6≤2*L a b → NearReady192 a b c) :
    ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤599 →
      c+6≤2*L a b → Goal a b c := by
  intro a b c late ha hb hb' hc
  have ready := select late ha hb hb' hc
  cases ready with
  | paired has => exact paired_grid192 proofs has
  | plain has => exact RectangularH3.SmallWide.grid_of_plain_residual152 has
  | selected off yes =>
      apply grid_of_selectPure_strict148 _ hb late.strict _ yes
      · have h := late.row
        omega
      · exact late.gap
  | fast yes => exact RectangularH3.SmallWide.CheckedCatalog148.grid_of_entry148 yes
  | sharp yes => exact grid_of_sharpReceipt149 yes

/-- Expose the actual five other checked row-4 API fields separately.
The finite-near slot is not converted into all of smallWide. -/
structure Row4Other192 : Prop where
  markedAtlas : ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤273 →
    2*L a b≤c+5 → Goal a b c
  narrowFans : ∀ {a b c}, Late full a b c → a≤24 → 274≤b → b≤599 →
    2*L a b≤c+5 → Goal a b c
  nineWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    c+6≤2*L a b → 4*(c-L a b)≤3*b → Goal a b c
  lowerSeamWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    c+6≤2*L a b → 3*b<4*(c-L a b) → Goal a b c
  coreFansWide : ∀ {a b c}, Late full a b c → a≤24 → 600≤b →
    2*L a b≤c+5 → Goal a b c

theorem exactRow4_of_classify192 (proofs : PairedProofs192)
    (select : ∀ {a b c}, Late full a b c → a≤24 → 65≤b → b≤599 →
      c+6≤2*L a b → NearReady192 a b c)
    (other : Row4Other192) : ExactRow4 :=
  row4Work_iff_exact149.mp ⟨finiteNear_of_classify192 proofs select,
    other.markedAtlas, other.narrowFans, other.nineWide, other.lowerSeamWide,
    other.coreFansWide⟩

#print axioms finiteNear_of_classify192
#print axioms exactRow4_of_classify192
end RectangularH3.SmallWide.Caps148
