import AxisGraphDirect
import ModularLift
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.Case3aD7
open Matrix AxisGraph Nodal
noncomputable section

abbrev D := Fin 3
abbrev O := Fin 20
abbrev I := D ⊕ O
abbrev B := Fin 36
abbrev A := Fin 10
abbrev G := Fin 8
abbrev Q := B ⊕ A

def marks : I ↪ B :=
  ⟨fun i => Fin.castLE (by decide : 23≤36) (finSumFinEquiv i),
    fun _ _ h => finSumFinEquiv.injective (Fin.ext (congrArg (fun z : B => z.val) h))⟩
def colourCode : Array Nat := #[0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,6,6,6,7,7,7,7,7,0,0,0,1,1,2,2,3,3,4,4,5,5,1,1,2,2,3,3,4,4,5,5]
def repData : Array Nat := #[0,3,5,7,9,11,13,18]
def p (q : Q) : G := ⟨colourCode[(finSumFinEquiv q : Fin 46).val]!,by
  revert q
  decide +kernel⟩
def rep (g : G) : B := ⟨repData[g.val]!,by
  revert g
  decide +kernel⟩
theorem rep_color : ∀ g : G, p (.inl (rep g)) = g := by decide +kernel
def widthData : Array Nat := #[20,21,21,21,21,21,18,18]
def sizeData : Array Nat := #[6,6,6,6,6,6,5,5]
def slotData : Array (Array Nat) := #[#[0,1,2,23,24,25],#[3,4,26,27,36,37],#[5,6,28,29,38,39],#[7,8,30,31,40,41],#[9,10,32,33,42,43],#[11,12,34,35,44,45],#[13,14,15,16,17],#[18,19,20,21,22]]
def outsideData : Array (Array Nat) := #[#[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],#[0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],#[0,1,2,3,4,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],#[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22],#[0,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,20,21,22],#[0,1,2,3,4,5,6,7,8,9,10,13,14,15,16,17,18,19,20,21,22],#[0,1,2,3,4,5,6,7,8,9,10,11,12,18,19,20,21,22],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]
def rowData : Array (Array Nat) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],#[0,7,14,3,4,5,6,1,8,9,10,11,13,12,2,15,16,17,18,19,20],#[0,7,14,3,4,5,6,1,8,9,10,11,12,13,2,15,16,17,18,19,20],#[0,7,14,3,4,5,6,1,8,9,10,11,12,13,2,15,16,17,18,19,20],#[0,7,14,3,4,5,6,1,8,9,10,11,12,13,2,15,16,17,18,19,20],#[0,7,14,3,4,5,6,1,8,9,10,11,12,13,2,15,16,17,18,19,20],#[0,6,12,3,4,5,1,7,8,9,10,11,2,13,14,15,16,17],#[0,6,12,3,4,5,1,7,8,9,10,11,2,13,14,15,16,17]]
def width (g : G) : Nat := widthData[g.val]!
def size (g : G) : Nat := sizeData[g.val]!
abbrev F (g : G) := Fin (width g)
abbrev S (g : G) := Fin (size g)
abbrev J (g : G) := Fin (size g + 1)
def slot (g : G) (j : S g) : Q :=
  finSumFinEquiv.symm ⟨(slotData[g.val]!)[j.val]!,by
    revert j g
    decide +kernel⟩
theorem slot_color : ∀ (g : G) (j : S g), p (slot g j)=g := by decide +kernel
def markAt (g : G) (i : F g) : I :=
  finSumFinEquiv.symm ⟨(outsideData[g.val]!)[i.val]!,by
    revert i g
    decide +kernel⟩
theorem mark_injective : ∀ g : G, Function.Injective (markAt g) := by
  unfold Function.Injective
  decide +kernel
theorem mark_outside : ∀ (g : G) (t : I), (¬ ∃ i : F g, markAt g i=t) →
    p (realMarks marks A t)=g := by decide +kernel
def vInt (q : Q) : ℤ := ((finSumFinEquiv q : Fin 46).val : ℤ)+1
def wInt (g : G) : ℤ := g.val
def v (q : Q) : ℂ := (vInt q : ℂ)
def w (g : G) : ℂ := (wInt g : ℂ)
theorem vInt_injective : Function.Injective vInt := by
  unfold Function.Injective
  decide +kernel
theorem v_injective : Function.Injective v := fun _ _ h => vInt_injective (Int.cast_injective h)
def ownerCoeffs : Array (Array ℕ) := #[#[57,44,79,74,29,4,71,10,85,64,23,82,65,64,15,62,45,24,71,46],#[57,60,87,70,33,52,99,30,89,52,55,22,17,96,47,34,77,64,99,62],#[41,84,99,6,53,40,31,38,33,24,71,82,33,76,3,62,61,84,43,14]]
def coeffInt (d : D) (t : I) : ℤ :=
  t.elim (fun j => if j=d then 1 else 0) (fun j => (((ownerCoeffs[d.val]!)[j.val]! : ℕ) : ℤ))
def coeff (d : D) (t : I) : ℂ := (coeffInt d t : ℂ)
theorem coeff_donor (d j : D) : coeff d (.inl j) = (if j=d then 1 else 0) := by
  by_cases h : j=d <;> simp [coeff,coeffInt,h]
def scale : ℤ := 5502622159812088949850305428800254892961651752960000000000
def secondSlot (g : G) (j : J g) : S g := ⟨min (j.val-1) (size g-1),by
  have hp : 0<size g := by
    revert g
    decide +kernel
  exact (Nat.min_le_right _ _).trans_lt (by omega)⟩
def row (g : G) (k : F g) : D × J g :=
  finProdFinEquiv.symm ⟨(rowData[g.val]!)[k.val]!,by
    revert k g
    decide +kernel⟩
def den (g : G) (j : S g) (i : F g) : ℤ :=
  vInt (realMarks marks A (markAt g i)) - vInt (slot g j)
def numer (g : G) (i : F g) : ℤ :=
  wInt g - wInt (p (realMarks marks A (markAt g i)))
theorem denom_exact : ∀ (g : G) (j : S g) (i : F g), (scale / den g j i) * den g j i = scale := by decide +kernel
theorem den_nonzero : ∀ (g : G) (j : S g) (i : F g), den g j i ≠ 0 := by decide +kernel
theorem scale_nonzero : (scale : ℂ) ≠ 0 := by norm_num [scale]
def raw (g : G) : Matrix (F g) (F g) ℤ := fun k i =>
  let (d,j) := row g k
  coeffInt d (markAt g i) *
    (if j.val=0 then scale else numer g i * (scale / den g (secondSlot g j) i))
def scaled (g : G) : Matrix (F g) (F g) ℂ := (raw g).map (Int.castRingHom ℂ)
theorem scaled_read (g : G) (k i : F g) :
    scaled g k i = (scale : ℂ) * (coeff (row g k).1 (markAt g i) *
       if (row g k).2.val=0 then 1 else
         weight p v w (slot g (secondSlot g (row g k).2)) (realMarks marks A (markAt g i))) := by
  rcases hk : row g k with ⟨d,j⟩
  by_cases h0 : j.val=0
  · simp [scaled,raw,hk,h0,coeff,mul_comm]
  · have hm := congrArg (fun z : ℤ => (z : ℂ)) (denom_exact g (secondSlot g j) i)
    push_cast at hm
    have hd : (den g (secondSlot g j) i : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (den_nonzero g (secondSlot g j) i)
    have he : ((scale / den g (secondSlot g j) i : ℤ) : ℂ) =
        (scale : ℂ) / (den g (secondSlot g j) i : ℂ) := (eq_div_iff hd).2 hm
    simp only [scaled,Matrix.map_apply,raw,hk,h0,if_false]
    change (((coeffInt d (markAt g i) * (numer g i * (scale / den g (secondSlot g j) i)) : ℤ) : ℂ)) =
      (scale : ℂ) * (coeff d (markAt g i) * weight p v w (slot g (secondSlot g j)) (realMarks marks A (markAt g i)))
    have hw : weight p v w (slot g (secondSlot g j)) (realMarks marks A (markAt g i)) =
        (numer g i : ℂ)/(den g (secondSlot g j) i : ℂ) := by
      simp [weight,den,v,w,numer,slot_color,Int.cast_sub]
    rw [Int.cast_mul,Int.cast_mul,he,hw]
    unfold coeff
    ring

#print axioms scaled_read
#print axioms mark_outside
end
end RectangularH3.Case3aD7
