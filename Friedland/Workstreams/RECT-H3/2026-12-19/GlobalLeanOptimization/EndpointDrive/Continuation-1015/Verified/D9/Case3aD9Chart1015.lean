import OddSecondOverlap1000
import AxisGraphDirect
import ModularLift
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.Case3aD9
open Matrix AxisGraph Nodal Gale
noncomputable section

abbrev D := Fin 3
abbrev O := Fin 17
abbrev I := D ⊕ O
abbrev B := Fin 40
abbrev A := Fin 10
abbrev G := Fin 10
abbrev Q := B ⊕ A
abbrev F := Fin 18

def s : I ↪ B :=
  ⟨fun i => Fin.castLE (by decide : 20≤40) (finSumFinEquiv i),
    fun _ _ h => finSumFinEquiv.injective (Fin.ext (congrArg (fun z : Fin 40 => z.val) h))⟩

def p : Q → G
  | .inl j => ⟨j.val % 10, Nat.mod_lt _ (by decide)⟩
  | .inr j => j

def rep (g : G) : B := Fin.castLE (by decide : 10≤40) g

theorem rep_color (g : G) : p (.inl (rep g)) = g := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt g.isLt

def slot (g : G) (j : Fin 5) : Q :=
  if hj : j.val<4 then .inl ⟨g.val+10*j.val,by omega⟩ else .inr g

theorem slot_color : ∀ (g : G) (j : Fin 5), p (slot g j)=g := by decide +kernel

def markCode (g : G) (i : F) : Nat :=
  if i.val < g.val then i.val else if i.val < g.val+9 then i.val+1 else i.val+2

def markAt (g : G) (i : F) : I :=
  finSumFinEquiv.symm ⟨markCode g i,by unfold markCode; split <;> (try split) <;> omega⟩

theorem mark_injective : ∀ g : G, Function.Injective (markAt g) := by
  unfold Function.Injective
  decide +kernel

theorem mark_outside : ∀ (g : G) (t : I), (¬ ∃ i : F, markAt g i=t) →
    p (realMarks s A t)=g := by decide +kernel

def vInt (q : Q) : ℤ :=
  q.elim (fun j => (j.val : ℤ)+1) (fun j => (j.val : ℤ)+41)
def wInt (g : G) : ℤ := g.val
def v (q : Q) : ℂ := (vInt q : ℂ)
def w (g : G) : ℂ := (wInt g : ℂ)

theorem vInt_injective : Function.Injective vInt := by
  unfold Function.Injective
  decide +kernel

theorem v_injective : Function.Injective v :=
  fun _ _ h => vInt_injective (Int.cast_injective h)

def ownerCoeffs : Array (Array ℕ) := #[#[57,44,79,74,29,4,71,10,85,64,23,82,65,64,15,62,45],#[24,71,46,57,60,87,70,33,52,99,30,89,52,55,22,17,96],#[47,34,77,64,99,62,41,84,99,6,53,40,31,38,33,24,71]]
def coeffInt (d : D) (t : I) : ℤ :=
  t.elim (fun j => if j=d then 1 else 0) (fun j => (((ownerCoeffs[d.val]!)[j.val]! : ℕ) : ℤ))
def coeff (d : D) (t : I) : ℂ := (coeffInt d t : ℂ)

theorem coeff_donor (d j : D) : coeff d (.inl j) = (if j=d then 1 else 0) := by
  by_cases h : j=d <;> simp [coeff,coeffInt,h]

def scale : ℤ := 30414093201713378043612608166064768844377641568960512000000000000

def secondSlot (j : Fin 6) : Fin 5 := ⟨j.val-1,by omega⟩
def row (k : F) : D × Fin 6 := finProdFinEquiv.symm k
def den (g : G) (j : Fin 5) (i : F) : ℤ :=
  vInt (realMarks s A (markAt g i)) - vInt (slot g j)
def numer (g : G) (i : F) : ℤ :=
  wInt g - wInt (p (realMarks s A (markAt g i)))

theorem denom_exact : ∀ (g : G) (j : Fin 5) (i : F),
    (scale / den g j i) * den g j i = scale := by decide +kernel

theorem den_nonzero : ∀ (g : G) (j : Fin 5) (i : F), den g j i ≠ 0 := by decide +kernel
theorem scale_nonzero : (scale : ℂ) ≠ 0 := by norm_num [scale]

def raw (g : G) : Matrix F F ℤ := fun k i =>
  let (d,j) := row k
  coeffInt d (markAt g i) *
    (if j.val=0 then scale else numer g i * (scale / den g (secondSlot j) i))

def scaled (g : G) : Matrix F F ℂ := (raw g).map (Int.castRingHom ℂ)

theorem scaled_read (g : G) (k i : F) :
    scaled g k i =
      (scale : ℂ) * (coeff (row k).1 (markAt g i) *
        if (row k).2.val=0 then 1 else
          weight p v w (slot g (secondSlot (row k).2)) (realMarks s A (markAt g i))) := by
  rcases hk : row k with ⟨d,j⟩
  by_cases h0 : j.val=0
  · simp [scaled,raw,hk,h0,coeff,mul_comm]
  · have hm := congrArg (fun z : ℤ => (z : ℂ)) (denom_exact g (secondSlot j) i)
    push_cast at hm
    have hd : (den g (secondSlot j) i : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (den_nonzero g (secondSlot j) i)
    have he : ((scale / den g (secondSlot j) i : ℤ) : ℂ) =
        (scale : ℂ) / (den g (secondSlot j) i : ℂ) := (eq_div_iff hd).2 hm
    simp only [scaled,Matrix.map_apply,raw,hk,h0,if_false]
    change (((coeffInt d (markAt g i) * (numer g i * (scale / den g (secondSlot j) i)) : ℤ) : ℂ)) =
      (scale : ℂ) * (coeff d (markAt g i) *
        weight p v w (slot g (secondSlot j)) (realMarks s A (markAt g i)))
    have hw : weight p v w (slot g (secondSlot j)) (realMarks s A (markAt g i)) =
        (numer g i : ℂ)/(den g (secondSlot j) i : ℂ) := by
      simp [weight,den,v,w,numer,slot_color,Int.cast_sub]
    rw [Int.cast_mul,Int.cast_mul,he,hw]
    unfold coeff
    ring

#print axioms scaled_read
end
end RectangularH3.Case3aD9
