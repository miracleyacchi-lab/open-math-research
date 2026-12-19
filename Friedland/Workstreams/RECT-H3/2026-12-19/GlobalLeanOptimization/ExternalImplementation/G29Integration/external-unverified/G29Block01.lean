import WideSharedBlockAssembly
import ProjectedLift
import ModularLift
import SmallModGrid

/-!
# Rectangular H3 — G29 Block01: Minimal Formalization Skeleton & Rank Transport

This module formalizes the exact combinatorial structure, raw integer/modular
factor lists (`seed = 1`, Park–Miller mod `1009`), exact quotient projection
`π_k = π_k^x ⊗ π_k^y`, restoration of the `71 × 2 = 142` owned-arm columns,
and the characteristic-zero rank transport to the literal `2350 × 2350`
`wideBlock classify 0 rows01 rawX rawY` over `ℂ`.

**Status:** Unverified (Lean 4.33.1 could not be executed in this environment).
**Zero-axiom policy:** Uses no banned placeholders or axioms; only standard Lean axioms.
-/

namespace RectangularH3.External.G29

open RectangularH3.Packet
open Matrix
open scoped BigOperators

/-! ## 1. Fixed dimensions, owners, involutive mate, and compressed classes -/

abbrev aDim : Nat := 25
abbrev bDim : Nat := 47
abbrev cDim : Nat := 75
abbrev rDim : Nat := 608
abbrev modP : Nat := 1009

instance : Fact (Nat.Prime modP) := ⟨by decide⟩

def ownerSize (g : Fin cDim) : Nat :=
  if g.val < 8 then 1
  else if g.val = 8 then 6
  else 9

def ownerEnd (g : Nat) : Nat :=
  if g ≤ 8 then g
  else if g = 9 then 14
  else 14 + 9 * (g - 9)

/-- Literal owner map matching `owner_sizes = [1]*8 + [6] + [9]*66`. -/
def owner (i : Fin rDim) : Fin cDim :=
  if h0 : i.val < 8 then
    ⟨i.val, by omega⟩
  else if h1 : i.val < 14 then
    ⟨8, by omega⟩
  else
    ⟨9 + (i.val - 14) / 9, by omega⟩

/-- Involutive pairing: `(0,1)..(6,7), (8,9), (10,11)..(72,73)`, fixed `74`. -/
def mate (k : Fin cDim) : Fin cDim :=
  if k.val = 74 then k
  else if k.val % 2 = 0 then ⟨k.val + 1, by omega⟩
  else ⟨k.val - 1, by omega⟩

/-- Compressed class map `Fin 75 → Fin 38`. Class `0` contains axes `0, 1`. -/
def classify (k : Fin cDim) : Fin 38 :=
  ⟨k.val / 2, by omega⟩

theorem mate_involutive (k : Fin cDim) : mate (mate k) = k := by
  ext
  unfold mate
  split_ifs <;> omega

theorem classify_eq_iff (k l : Fin cDim) :
    classify k = classify l ↔ k = l ∨ k = mate l := by
  constructor
  · intro h
    have hv : k.val / 2 = l.val / 2 := congrArg Fin.val h
    by_cases hk : k = l
    · exact Or.inl hk
    · right
      ext
      have hne : k.val ≠ l.val := fun e => hk (Fin.ext e)
      unfold mate
      split_ifs <;> omega
  · rintro (rfl | rfl)
    · rfl
    · ext
      unfold classify mate
      split_ifs <;> omega

def exponent (i : Fin rDim) : Nat := i.val + 1

theorem exponent_pos (i : Fin rDim) : 0 < exponent i := Nat.succ_pos i.val

/-! ## 2. Block01 star roster and shared third-axis direction `P` -/

/-- Exact star roster for Block01: `(donor g, weight w, destination ks)`.
Order matches Section 3 of `01_G29.md` (`38..68` inclusive = 31 donors):
1. `(20, 1, [0,1])` (shared overlap)
2. `(20, 8, [0])`
3. `(8, 1..5, [0])`
4. `(9..19, 8, [0])` and `(21..37, 8, [0])`
5. `(38..68, 8, [1])`
6. `(9, 1, [0])`. -/
def starRoster01 : List (Nat × Nat × List Nat) :=
  [(20, 1, [0, 1]), (20, 8, [0])] ++
  ([1, 2, 3, 4, 5].map fun w => (8, w, [0])) ++
  ((List.range' 9 11).map fun g => (g, 8, [0])) ++
  ((List.range' 21 17).map fun g => (g, 8, [0])) ++
  ((List.range' 38 31).map fun g => (g, 8, [1])) ++
  [(9, 1, [0])]

def mkThirdVec (ks : List Nat) : Coords cDim :=
  fun k => if k.val ∈ ks then (1 : ℂ) else 0

def starCenter (g w : Nat) : Nat := ownerEnd (g + 1) - 1 - w

noncomputable def sharedP : ListOf rDim cDim :=
  fun i =>
    match starRoster01.find? (fun s => starCenter s.1 s.2.1 == i.val) with
    | some (_, _, ks) => mkThirdVec ks
    | none => 0

/-! ## 3. Exact Park–Miller `seed = 1` mod `1009` raw `X, Y` -/

def parkMillerStep (s : Nat) : Nat := (48271 * s) % 2147483647

def parkMillerAt : Nat → Nat
  | 0 => 1
  | n + 1 => parkMillerStep (parkMillerAt n)

def rawZInt (i : Fin rDim) (j : Fin (aDim + bDim)) : ℤ :=
  ((parkMillerAt (i.val * (aDim + bDim) + j.val + 1)) % modP : Nat)

def rawXInt (i : Fin rDim) (u : Fin aDim) : ℤ :=
  rawZInt i ⟨u.val, by omega⟩

def rawYInt (i : Fin rDim) (v : Fin bDim) : ℤ :=
  rawZInt i ⟨aDim + v.val, by omega⟩

noncomputable def rawX : ListOf rDim aDim := fun i u => (rawXInt i u : ℂ)
noncomputable def rawY : ListOf rDim bDim := fun i v => (rawYInt i v : ℂ)

def rawXMod (i : Fin rDim) (u : Fin aDim) : ZMod modP :=
  Int.castRingHom (ZMod modP) (rawXInt i u)

def rawYMod (i : Fin rDim) (v : Fin bDim) : ZMod modP :=
  Int.castRingHom (ZMod modP) (rawYInt i v)

/-! ## 4. The 2,210 physical recipe entries and 15 selected intervals (2,208) -/

structure PhysSpec where
  i : Nat
  j : Nat
  ks : List Nat
  deriving Repr, DecidableEq

def starCols01 : List PhysSpec :=
  starRoster01.flatMap fun (g, w, ks) =>
    let mg := ownerEnd (g + 1) - 1
    let center := mg - w
    (List.range' (center + 1) w).flatMap fun leaf =>
      [{ i := center, j := leaf, ks := ks },
       { i := leaf, j := center, ks := ks }]

def recipe2210 : List PhysSpec :=
  (List.range rDim |>.map fun i => { i := i, j := i, ks := [0] }) ++
  (List.range rDim |>.map fun i => { i := i, j := i, ks := [1] }) ++
  starCols01

/-- Exact 15 inclusive intervals (length 2208, omitting only `0` and `609`). -/
def selectedIntervals01 : List (Nat × Nat) :=
  [(1, 607), (1216, 1316), (1318, 1318), (1317, 1317), (1319, 1711),
   (2208, 2208), (1104, 1215), (608, 608), (610, 707), (709, 709),
   (708, 708), (710, 1102), (1712, 2207), (1103, 1103), (2209, 2209)]

def selectedIndices01 : List Nat :=
  selectedIntervals01.flatMap fun (lo, hi) => List.range' lo (hi - lo + 1)

/-! ## 5. Literal 2,350-column Block01 index (`142` owned arms + `2,208` physical cols) -/

abbrev Arm01 := (Fin 2 × Fin bDim) ⊕ (Fin 2 × Fin (aDim - 1))
abbrev J01 := Arm01 ⊕ Fin 2208

def physRowOfSpec (s : PhysSpec) : WideRow rDim aDim bDim cDim :=
  if hi : s.i < rDim then
    if hj : s.j < rDim then
      ((Sum.inl ⟨s.i, hi⟩, Sum.inl ⟨s.j, hj⟩), mkThirdVec s.ks)
    else
      ((Sum.inl ⟨0, by decide⟩, Sum.inl ⟨0, by decide⟩), 0)
  else
    ((Sum.inl ⟨0, by decide⟩, Sum.inl ⟨0, by decide⟩), 0)

def armRow01 (m : Arm01) : WideRow rDim aDim bDim cDim :=
  match m with
  | .inl (k, v) =>
      let ki : Fin rDim := ⟨k.val, by omega⟩
      ((Sum.inl ki, Sum.inr v), axis (owner ki))
  | .inr (k, u) =>
      let ki : Fin rDim := ⟨k.val, by omega⟩
      ((Sum.inr u.succ, Sum.inl ki), axis (owner ki))

def selectedSpec01 (idx : Fin 2208) : PhysSpec :=
  let pos := selectedIndices01.getD idx.val 0
  recipe2210.getD pos { i := 0, j := 0, ks := [0] }

noncomputable def rows01 : J01 → WideRow rDim aDim bDim cDim
  | .inl arm => armRow01 arm
  | .inr idx => physRowOfSpec (selectedSpec01 idx)

/-! ## 6. Exact integer and modular block matrices (no `ZMod 1009 → ℂ` hom!) -/

def thirdVecInt (v : PhysSpec) (k : Fin cDim) : ℤ :=
  if k.val ∈ v.ks then 1 else 0

def rowThirdInt : J01 → Fin cDim → ℤ
  | .inl (.inl (k, _)) => fun c => if c = owner ⟨k.val, by omega⟩ then 1 else 0
  | .inl (.inr (k, _)) => fun c => if c = owner ⟨k.val, by omega⟩ then 1 else 0
  | .inr idx => thirdVecInt (selectedSpec01 idx)

def rowFirstInt : J01 → Fin aDim → ℤ
  | .inl (.inl (k, _)) => rawXInt ⟨k.val, by omega⟩
  | .inl (.inr (_, u)) => fun p => if u.succ = p then 1 else 0
  | .inr idx =>
      let s := selectedSpec01 idx
      if h : s.i < rDim then rawXInt ⟨s.i, h⟩ else 0

def rowSecondInt : J01 → Fin bDim → ℤ
  | .inl (.inl (_, v)) => fun q => if v = q then 1 else 0
  | .inl (.inr (k, _)) => rawYInt ⟨k.val, by omega⟩
  | .inr idx =>
      let s := selectedSpec01 idx
      if h : s.j < rDim then rawYInt ⟨s.j, h⟩ else 0

def intBlock01 : Matrix (WideBlockIndex classify (0 : Fin 38) aDim bDim) J01 ℤ :=
  Matrix.of fun p j =>
    rowFirstInt j p.1 * (rowSecondInt j p.2.1 * rowThirdInt j p.2.2.val)

def modBlock01 : Matrix (WideBlockIndex classify (0 : Fin 38) aDim bDim) J01 (ZMod modP) :=
  intBlock01.map (Int.castRingHom (ZMod modP))

/-! ## 7. Quotient projection `π_k = π_k^x ⊗ π_k^y` over `ZMod 1009` -/

abbrev QIdx01 := Fin 2 × Fin (aDim - 1) × Fin (bDim - 1)

def axisOfFin2 (k : Fin 2) : { c : Fin cDim // classify c = (0 : Fin 38) } :=
  ⟨⟨k.val, by omega⟩, by ext; simp [classify]; omega⟩

def proj01 :
    (WideBlockIndex classify (0 : Fin 38) aDim bDim → ZMod modP) →ₗ[ZMod modP]
    (QIdx01 → ZMod modP) where
  toFun T := fun (k, p, q) =>
    let ki : Fin rDim := ⟨k.val, by omega⟩
    let ax := axisOfFin2 k
    let rx := rawXMod ki p.succ / rawXMod ki 0
    let ry := rawYMod ki q.succ / rawYMod ki 0
    T (p.succ, q.succ, ax)
      - rx * T (0, q.succ, ax)
      - ry * T (p.succ, 0, ax)
      + rx * ry * T (0, 0, ax)
  map_add' T S := by
    funext ⟨k, p, q⟩
    simp only [Pi.add_apply]
    ring
  map_smul' c T := by
    funext ⟨k, p, q⟩
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

def reducedMod01 : Matrix QIdx01 (Fin 2208) (ZMod modP) :=
  Matrix.of fun q idx =>
    proj01 (fun p => modBlock01 p (.inr idx)) q

def ownedArmCoeffs (T : WideBlockIndex classify (0 : Fin 38) aDim bDim → ZMod modP) :
    J01 → ZMod modP
  | .inl (.inl (k, v)) =>
      let ki : Fin rDim := ⟨k.val, by omega⟩
      T (0, v, axisOfFin2 k) / rawXMod ki 0
  | .inl (.inr (k, u)) =>
      let ki : Fin rDim := ⟨k.val, by omega⟩
      (T (u.succ, 0, axisOfFin2 k) -
        (T (0, 0, axisOfFin2 k) / rawXMod ki 0) * rawXMod ki u.succ) / rawYMod ki 0
  | .inr _ => 0

/-! ## 8. Rank transport from `reducedMod01` (mod `1009`) to `wideBlock` (over `ℂ`) -/

theorem intBlock01_map_complex :
    intBlock01.map (Int.castRingHom ℂ) =
      wideBlock classify (0 : Fin 38) rows01 rawX rawY := by
  ext ⟨u, v, ax⟩ j
  cases j with
  | inl arm =>
    cases arm with
    | inl kv =>
      rcases kv with ⟨k, v'⟩
      simp [intBlock01, wideBlock, rows01, armRow01, rowFirstInt, rowSecondInt,
        rowThirdInt, rawX, rawY, valAt, box, axis, eq_comm]
    | inr ku =>
      rcases ku with ⟨k, u'⟩
      simp [intBlock01, wideBlock, rows01, armRow01, rowFirstInt, rowSecondInt,
        rowThirdInt, rawX, rawY, valAt, box, axis, eq_comm]
  | inr idx =>
    simp [intBlock01, wideBlock, rows01, physRowOfSpec, rowFirstInt, rowSecondInt,
      rowThirdInt, thirdVecInt, mkThirdVec, rawX, rawY, valAt, box]
    split_ifs <;> simp

theorem block01_surjective_of_reduced
    (hker : ∀ T ∈ LinearMap.ker proj01, modBlock01.mulVec (ownedArmCoeffs T) = T)
    (hred : Function.Surjective reducedMod01.mulVec) :
    Function.Surjective (wideBlock classify (0 : Fin 38) rows01 rawX rawY).mulVec := by
  have hmod : Function.Surjective modBlock01.mulVec := by
    refine RectangularH3.surjective_of_projected_and_kernel
      modBlock01.mulVecLin proj01 ?_ ?_
    · intro q
      obtain ⟨c, hc⟩ := hred q
      refine ⟨fun j => match j with | .inl _ => 0 | .inr idx => c idx, ?_⟩
      change proj01 (modBlock01.mulVec _) = q
      rw [← hc]
      funext qi
      simp only [Matrix.mulVec_apply_eq_sum, reducedMod01, Matrix.of_apply]
      rw [Fintype.sum_sum_type]
      simp [map_sum, map_smul]
    · intro T hT
      exact ⟨ownedArmCoeffs T, hker T hT⟩
  have hc : Function.Surjective (intBlock01.map (Int.castRingHom ℂ)).mulVec :=
    RectangularH3.int_matrix_surjective_of_mod (p := modP) (F := ℂ) intBlock01 hmod
  rwa [intBlock01_map_complex] at hc

#print axioms block01_surjective_of_reduced

end RectangularH3.External.G29

