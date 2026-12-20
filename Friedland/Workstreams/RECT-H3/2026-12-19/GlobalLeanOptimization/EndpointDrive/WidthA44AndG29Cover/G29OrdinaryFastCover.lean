import G29RouteLeading
namespace RectangularH3.External.G29
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 15000

def OrdinaryZeroAt (k : Fin 2) (i : Fin 1103) : Prop :=
  transposeRestricted01 reducedMod01 k (ordinaryPick01 k i) (literalSharedQVec01 k) = 0

structure OrdinaryZeroRun where
  lo : Nat
  len : Nat
  sound : ∀ k i, lo ≤ i.val → i.val < lo + len → OrdinaryZeroAt k i

def OrdinaryZeroRun.ofFin (lo len : Nat) (h : lo+len ≤ 1103)
    (proof : ∀ k (j : Fin len), OrdinaryZeroAt k ⟨lo+j.val,by omega⟩) :
    OrdinaryZeroRun where
  lo := lo
  len := len
  sound := by
    intro k i h₀ h₁
    let j : Fin len := ⟨i.val-lo,by omega⟩
    have he : (⟨lo+j.val,by have := j.isLt; omega⟩ : Fin 1103) = i := by
      apply Fin.ext
      change lo+(i.val-lo)=i.val
      omega
    exact he ▸ proof k j

def OrdinaryZeroRun.contains (i : Nat) (b : OrdinaryZeroRun) : Bool :=
  decide (b.lo ≤ i ∧ i < b.lo+b.len)

def coverOrdinaryZero01 (bs : List OrdinaryZeroRun) : Bool :=
  (List.range 1103).all (fun i => bs.any (OrdinaryZeroRun.contains i))

theorem ordinary_zero_of_checked_runs (bs : List OrdinaryZeroRun)
    (h : coverOrdinaryZero01 bs = true) (k : Fin 2) (i : Fin 1103) : OrdinaryZeroAt k i := by
  have c := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp c
  have hi : b.lo ≤ i.val ∧ i.val < b.lo+b.len := of_decide_eq_true hb
  exact b.sound k i hi.1 hi.2

theorem block01_surj_from_checked_runs
    (bs : List OrdinaryZeroRun) (h : coverOrdinaryZero01 bs = true)
    (hP : ∀ k, Function.Injective (ordinaryLeading01 k).mulVec) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec :=
  block01_surj_from_leading_and_rows01 hP (ordinary_zero_of_checked_runs bs h)

#print axioms ordinary_zero_of_checked_runs
#print axioms block01_surj_from_checked_runs
end
end RectangularH3.External.G29
