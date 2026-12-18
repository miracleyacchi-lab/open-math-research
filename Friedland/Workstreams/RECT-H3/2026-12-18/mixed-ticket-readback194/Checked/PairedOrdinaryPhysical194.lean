import PairedCatalogAssemble190
import PairedTaggedClose188

/-! An ordinary seat can be closed at its original slot even if other
slots in this receiver carry two tickets. -/
namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split186
noncomputable section

variable {a b c r : ℕ} {M W T : Fin a → ℕ} {g : Fin a}
variable {R : (Σ i, Fin (M i)) ≃ Fin r} {next : Equiv.Perm (Fin a)}
variable {F : MidFrames b M} {P : ∀ i, Fin (M i) → Fin a} {I J S : Type*}

def catalog_physical_seat194
    (B : CatalogMiddle R next F g I J S) (s : S)
    (mark : Fin (b-M g) → Fin r) (start : Fin a → ℕ)
    (labelVal : ∀ o (l : Fin (M o)), (lab R o l).val = start o + l.val)
    (masked : ∀ i : J, CatalogMaskTrace (B.bank i) W T P)
    (check : ∀ j i, B.decode s = .inr i →
      ∀ k : Fin (B.bank i).spec.survivors.length,
        (B.bank i).order.symm j = .inl (.inr k) →
        (mark j).val=start (B.bank i).donor + W (B.bank i).donor + (masked i).tailIndex.val)
    (rawOrigin : ∀ (x : RawVar r b → ℂ) (z : ListOf r c), ChartsAt R next F x →
      ∀ j l, B.tag s j=some l →
        box (axis g) (middleRaw x l) (z (mark j)) ∈
          sameRaw R next (withSplitAddress R W T P) (middleRaw x) z) :
    PhysicalMiddleSeat (c:=c) R next (withSplitAddress R W T P) F g mark where
  matrix := B.matrix s
  rows := fun x => B.row x s
  rank := B.localRank s
  project := fun x _ j => B.projectCol x s j
  origin := by
    intro x z hx j
    cases h : B.tag s j with
    | some l =>
      rw [B.readRaw x s j l h]
      exact rawOrigin x z hx j l h
    | none =>
      obtain ⟨i,k,hi,hk⟩ := B.masked s j h
      rw [CatalogMiddle.row,hi,Sum.elim_inr]
      exact (masked i).origin start labelVal x z hx j k hk (mark j) (check j i hi k hk)

#print axioms catalog_physical_seat194
end
end RectangularH3.SmallWide.Paired186
