import G29FullPair1011PhysicalFactors
import G29FullPair1011Address
import G29SharedCoordinateElimination

namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section
set_option maxHeartbeats 1500000

abbrev O := Fin 2 × Fin 607
abbrev H := Fin 2
abbrev Retained := O ⊕ H
abbrev Phys := WideBlockIndex classify (5 : Fin 38) 25 47

def keySide : Retained → Fin 2
  | .inl q => q.1
  | .inr s => s
def keyCell : Retained → Nat
  | .inl q => skipCell q.1 q.2
  | .inr s => missingLocal s

theorem keyCell_lt (p : Retained) : keyCell p<608 := by
  cases p with
  | inl q => exact (skipCell_bounds q.1 q.2).1
  | inr s => exact missingLocal_bound s

def physicalOf (p : Retained) : Phys :=
  (⟨physAxis (keySide p) (keyCell p/38), by
    have h := physAxis_le (keySide p) (keyCell p/38)
    have hp := keyCell_lt p
    omega⟩,
   ⟨physAxis (keySide p) (keyCell p%38), by
    have h := physAxis_le (keySide p) (keyCell p%38)
    omega⟩,
   ⟨axisOfSide (keySide p),by
    apply Fin.ext
    change ((keySide p).val+10)/2=5
    have hs := (keySide p).isLt
    omega⟩)

theorem physical_keeps (p : Retained) :
    keep (keySide p) (physicalOf p).1.val ∧ keep (keySide p) (physicalOf p).2.1.val :=
  ⟨physAxis_keep _ _,physAxis_keep _ _⟩

def projectedRows : Retained → WideRow 608 25 47 75
  | .inl q => ordinaryRow q.1 q.2
  | .inr s => sharedRow s

def projectedA : Matrix Retained Retained ℂ :=
  Matrix.of fun p j => wideBlock classify (5 : Fin 38) projectedRows witnessX witnessY (physicalOf p) j

theorem coverRead (s : Fin 2) (i : Fin 607) : covers s i := by
  have hs : s=0 ∨ s=1 := by
    by_cases h : s.val=0
    · exact Or.inl (Fin.ext h)
    · have := s.isLt
      exact Or.inr (Fin.ext (by omega))
  rcases hs with h|h
  · exact h.symm ▸ ordinaryCovers0 i
  · exact h.symm ▸ ordinaryCovers1 i

theorem address_eq_iff (p : Retained) (q : O) :
    ((ordinaryRead q.1 q.2).2.2.1=(physicalOf p).1.val ∧
      (ordinaryRead q.1 q.2).2.2.2=(physicalOf p).2.1.val ∧ q.1=keySide p) ↔
    p=.inl q := by
  constructor
  · rintro ⟨hu,hv,hs⟩
    have hc := coverRead q.1 q.2
    unfold covers at hc
    have hu' : (ordinaryRead q.1 q.2).2.2.1 = physAxis q.1 (skipCell q.1 q.2/38) :=
      congrArg Prod.fst hc
    have hv' : (ordinaryRead q.1 q.2).2.2.2 = physAxis q.1 (skipCell q.1 q.2%38) :=
      congrArg Prod.snd hc
    have hx : physAxis q.1 (skipCell q.1 q.2/38) = physAxis (keySide p) (keyCell p/38) :=
      hu'.symm.trans hu
    have hy : physAxis q.1 (skipCell q.1 q.2%38) = physAxis (keySide p) (keyCell p%38) :=
      hv'.symm.trans hv
    rw [hs] at hx hy
    have hcell : skipCell (keySide p) q.2=keyCell p := physAxis_pair_injective (keySide p) hx hy
    cases p with
    | inl q' =>
      have he : q'.2=q.2 := skipCell_injective q'.1 hcell.symm
      exact congrArg Sum.inl (Prod.ext hs.symm he)
    | inr s =>
      exact ((skipCell_bounds s q.2).2 hcell).elim
  · rintro rfl
    have h := coverRead q.1 q.2
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h,rfl⟩

theorem axisOfSide_injective : Function.Injective axisOfSide := by
  intro x y h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change x.val+10=y.val+10 at hv
  omega

theorem projected_ordinary (p : Retained) (q : O) :
    projectedA p (.inl q) = if p=.inl q then 1 else 0 := by
  change witnessX (firstOfOrdinary q.1 q.2) (physicalOf p).1 *
    (witnessY (secondOfOrdinary q.1 q.2) (physicalOf p).2.1 *
      axis (axisOfSide q.1) (axisOfSide (keySide p))) = _
  by_cases hs : q.1=keySide p
  · have hx := ordinaryX_factor q.1 q.2 (physicalOf p).1 (hs.symm ▸ (physical_keeps p).1)
    have hy := ordinaryY_factor q.1 q.2 (physicalOf p).2.1 (hs.symm ▸ (physical_keeps p).2)
    rw [hx,hy]
    have he := address_eq_iff p q
    by_cases hu : (ordinaryRead q.1 q.2).2.2.1=(physicalOf p).1.val <;>
      by_cases hv : (ordinaryRead q.1 q.2).2.2.2=(physicalOf p).2.1.val <;>
      simp_all [axis]
  · have hne : axisOfSide q.1 ≠ axisOfSide (keySide p) := fun h => hs (axisOfSide_injective h)
    have hn : p ≠ .inl q := fun h => hs (congrArg keySide h).symm
    simp [axis,hne,hn]

theorem projected_shared_holes (s h : H) :
    projectedA (.inr s) (.inr h) = if s=h then 1 else 0 := by
  have ht (k : Fin 2) : k=0 ∨ k=1 := by
    by_cases hv : k.val=0
    · exact Or.inl (Fin.ext hv)
    · have := k.isLt
      exact Or.inr (Fin.ext (by omega))
  rcases ht s with hs|hs <;> rcases ht h with hh|hh <;> subst s <;> subst h
  · change witnessX 66 9 * (witnessY 67 12 * (axis 10 + axis 11 : Coords 75) 10) = _
    rw [sharedX66On0 _ (by unfold keep; decide),sharedY67On0 _ (by unfold keep; decide)]
    simp [axis]
  · change witnessX 67 9 * (witnessY 66 12 * (axis 10 + axis 11 : Coords 75) 10) = _
    rw [sharedX67On0 _ (by unfold keep; decide),sharedY66On0 _ (by unfold keep; decide)]
    simp
  · change witnessX 66 1 * (witnessY 67 2 * (axis 10 + axis 11 : Coords 75) 11) = _
    rw [sharedX66On1 _ (by unfold keep; decide),sharedY67On1 _ (by unfold keep; decide)]
    simp
  · change witnessX 67 1 * (witnessY 66 2 * (axis 10 + axis 11 : Coords 75) 11) = _
    rw [sharedX67On1 _ (by unfold keep; decide),sharedY66On1 _ (by unfold keep; decide)]
    simp [axis]

theorem projected_surjective : Function.Surjective projectedA.mulVec :=
  surjective_of_coordinates_and_shared projectedA Sum.inl Sum.inr projected_ordinary projected_shared_holes

#print axioms projected_ordinary
#print axioms projected_shared_holes
#print axioms projected_surjective
end
end RectangularH3.External.G29.FullPair1011
