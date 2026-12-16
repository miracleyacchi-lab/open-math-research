import FourExtra
import FourChosen
import Mathlib.Tactic.NormNum

/-! Actual graph rows read exactly the omitted slots of the checked square
block. The omitted-slot cardinal equals the number of extra first rows. -/
namespace RectangularH3.Four
open Nodal Model
noncomputable section

def chartTheta (z : Fin 4) (t : ℂ) : ℂ :=
  if z = 2 then t else if z = 3 then t⁻¹ else 2

theorem rCoef_expand (z : Fin 4) (w : Fin 4 → ℂ) (t : ℂ) (ht : t ≠ 0)
    (hz : w z = 0) (hw : w 1 = chartTheta z t * w 0) (j : Fin 4) :
    w j = ∑ l : Fin 2, rCoef z t l j * w (target z l) := by
  fin_cases z
  · have h0 : w 0 = 0 := hz
    have h1 : w 1 = 0 := by rw [hw,h0,mul_zero]
    fin_cases j <;> simp [Fin.sum_univ_two,rCoef,target,h0,h1]
  · have h1 : w 1 = 0 := hz
    have h0 : w 0 = 0 := by
      have he : (2 : ℂ)*w 0 = 0 := by
        rw [← h1]
        simpa [chartTheta] using hw.symm
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    fin_cases j <;> simp [Fin.sum_univ_two,rCoef,target,h0,h1]
  · have h1 : w 1 = t*w 0 := by simpa [chartTheta] using hw
    have h2 : w 2 = 0 := hz
    fin_cases j <;> simp [Fin.sum_univ_two,rCoef,target,backup,h1,h2]
  · have h1 : w 1 = t⁻¹*w 0 := by simpa [chartTheta] using hw
    have h0 : w 0 = t*w 1 := by rw [h1,← mul_assoc,mul_inv_cancel₀ ht,one_mul]
    have h3 : w 3 = 0 := hz
    fin_cases j <;> simp [Fin.sum_univ_two,rCoef,target,backup,h0,h3]

namespace GroupSizes
variable {x y b n : ℕ} (D : GroupSizes x y b)

abbrev Omitted := { j : Slots x y // j ∉ Set.range D.chosen }

theorem cardOmitted : Fintype.card D.Omitted = 2*(x+y+2)-(b+4) := by
  change Fintype.card (↥((Set.range D.chosen)ᶜ) : Type) = _
  rw [Fintype.card_compl_set,Fintype.card_range,D.cardChecked,cardSlots]

def omittedEquiv (hn : n = 2*(x+y+2)-(b+4)) : Fin n ≃ D.Omitted :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,D.cardOmitted,hn])

def omitted (hn : n = 2*(x+y+2)-(b+4)) (l : Fin n) : Slots x y := (D.omittedEquiv hn l).val

theorem omitted_is_omitted (hn : n = 2*(x+y+2)-(b+4)) (l : Fin n) :
    D.omitted hn l ∉ Set.range D.chosen := (D.omittedEquiv hn l).property

theorem omitted_source_ne_anchor (hn : n = 2*(x+y+2)-(b+4)) (l : Fin n) :
    (D.omitted hn l).1 ≠ anchor x y := by
  intro h
  have hh : D.omitted hn l = anchorSlot x y (D.omitted hn l).2 := Prod.ext h rfl
  exact D.omitted_is_omitted hn l (hh ▸ D.anchor_chosen (D.omitted hn l).2)

variable (hx : 0 < x) (hy : 0 < y) (hn : n = 2*(x+y+2)-(b+4))

def omega (l : Fin n) (j : D.Cols) : ℂ :=
  unit (D.rep hx hy (slotTarget (D.omitted hn l))) j - unit (D.selected (D.omitted hn l).1) j

def support (l : Fin n) : Off (D.rep hx hy 0) :=
  ⟨D.selected (D.omitted hn l).1, fun eq => D.omitted_source_ne_anchor hn l
    (D.selected.injective (eq.trans (D.selected_anchor hx hy).symm))⟩

theorem omega_sum (l : Fin n) : ∑ j, D.omega hx hy hn l j = 0 := by
  simp [omega,unit,Finset.sum_sub_distrib]

theorem omega_support (l : Fin n) :
    D.omega hx hy hn l (D.support hx hy hn l).val ≠ 0 := by
  have hh : D.selected (D.omitted hn l).1 ≠ D.rep hx hy (slotTarget (D.omitted hn l)) := by
    intro eq
    have he : (D.omitted hn l).1.1 = slotTarget (D.omitted hn l) := congrArg Sigma.fst eq
    exact target_ne _ _ he.symm
  simp [omega,support,unit,hh]

def model (g : D.Vars → ℂ) : Model D.Cols n where
  grp := Sigma.fst
  rep := D.rep hx hy
  hrep := fun _ => rfl
  w := fun j => g (.inl j)
  v := D.node
  hvinj := D.node_injective
  theta := fun j => chartTheta j.1 (g (.inr j))
  htheta := by
    change chartTheta 1 (g (.inr (D.rep hx hy 1))) ≠ 1
    simp [chartTheta]
  support := D.support hx hy hn
  omega := D.omega hx hy hn
  hsum := D.omega_sum hx hy hn
  hω := D.omega_support hx hy hn

end GroupSizes
end
end RectangularH3.Four
