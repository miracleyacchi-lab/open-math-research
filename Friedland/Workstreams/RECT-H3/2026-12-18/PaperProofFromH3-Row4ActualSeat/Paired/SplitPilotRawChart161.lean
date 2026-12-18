import SplitCoordinateCharts161
import SplitPilotMiddle161
import SplitPilotPhysical161

namespace RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161
open Matrix Classical
noncomputable section

def left26 : Fin (66-40) ↪ Fin 66 := Fin.castLEEmb (by decide)
def right27 : Fin (66-39) ↪ Fin 66 where
  toFun i := ⟨39+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j h; exact Fin.ext (by have := congrArg Fin.val h; change 39+i.val=39+j.val at this; omega)

abbrev Address := Fin 40 ⊕ (Fin 39 ⊕ (Fin 40 ⊕ Fin 12))
def loc : Address → ℕ
  | .inl j => 553+j.val
  | .inr (.inl j) => j.val
  | .inr (.inr (.inl j)) => 513+j.val
  | .inr (.inr (.inr j)) => 147+j.val

theorem loc_i : Function.Injective loc := by
  rintro (i | i | i | i) (j | j | j | j) h <;> simp only [loc] at h
  all_goals have hi := i.isLt; have hj := j.isLt
  all_goals try omega
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq]
  all_goals exact Fin.ext (by omega)

def scatter (X : Address → Fin 66 → ℂ) : ListOf 593 66 := by
  classical
  exact fun j => if h : ∃ a, loc a=j.val then X (Classical.choose h) else 0

theorem scatter_loc (X : Address → Fin 66 → ℂ) (a : Address) (j : Fin 593) (h : loc a=j.val) :
    scatter X j=X a := by
  have he : ∃ t, loc t=j.val := ⟨a,h⟩
  have ht : Classical.choose he=a := loc_i ((Classical.choose_spec he).trans h.symm)
  simp only [scatter,dif_pos he,ht]

abbrev head14 (y : ListOf 593 66) : Matrix (Fin 40) (Fin 66) ℂ := labels y (lab roster (next donor))
abbrev head0 (y : ListOf 593 66) : Matrix (Fin 39) (Fin 66) ℂ := labels y (lab roster 0)
abbrev owner13 (y : ListOf 593 66) : Matrix (Fin 40) (Fin 66) ℂ := labels y (lab roster donor)

/-- Concrete middle mark specialization tying the seed, the 15 repair
rows and the 12 distinct completion marks to the two literal quotients. -/
theorem pilot_exact_middle_chart :
    ∃ (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66)
      (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
      (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
      (y : ListOf 593 66),
      let H := literalHeadQuotient E₁ (head14 y)
      let F := literalHeadQuotient E₂ (head0 y)
      (∀ j, outPart E j = fixed j) ∧
      QuotientSplit (head14 y) H ∧
      QuotientSplit (head0 y) F ∧
      owner13 y*H=seed ∧
      (∀ j : Repair,
        vecMul (vecMul (repairCoeffs E (owner13 y*H) j)
          (owner13 y)) F = axis (seatAxis (.inl j))) ∧
      (∀ j : Fin 12, vecMul (y (completion j)) F = axis (seatAxis (.inr j))) := by
  obtain ⟨E₁,h₁⟩ := packet_pivot_equiv97 (show 40+(66-40)=66 by decide) left26
  obtain ⟨E₂,h₂⟩ := packet_pivot_equiv97 (show 39+(66-39)=66 by decide) right27
  have hd (i : Fin 26) (j : Fin 27) : outPart E₁ i≠outPart E₂ j := by
    rw [h₁,h₂]
    intro h
    have hq := congrArg Fin.val h
    change i.val=39+j.val at hq
    omega
  let H := literalHeadQuotient E₁ (coordHead E₁)
  let F := literalHeadQuotient E₂ (coordHead E₂)
  obtain ⟨E,Y,O,hE,hA,hY,hO⟩ := pilot_repair_axis_realization H F (two_coordinate_quotients_onto E₁ E₂ hd)
  let X : Address → Fin 66 → ℂ := Sum.elim (coordHead E₁) (Sum.elim (coordHead E₂) (Sum.elim Y O))
  let y := scatter X
  have hA' : head14 y = coordHead E₁ := by
    ext i j
    exact congrFun (scatter_loc X (.inl i) (lab roster (next donor) i) (by
      change 553+i.val=_
      exact (roster_number (next donor) i).symm)) j
  have hB' : head0 y = coordHead E₂ := by
    ext i j
    exact congrFun (scatter_loc X (.inr (.inl i)) (lab roster 0 i) (by
      change i.val=(roster ⟨0,(i : Fin (m 0))⟩).val
      simpa only [show p 0=0 by decide,zero_add] using (roster_number 0 i).symm)) j
  have hY' : owner13 y = Y := by
    ext i j
    exact congrFun (scatter_loc X (.inr (.inr (.inl i))) (lab roster donor i) (by
      exact (roster_number donor i).symm)) j
  refine ⟨E₁,E₂,E,y,?_⟩
  simp only [hA',hB',hY']
  refine ⟨hE, literalHeadQuotient_split _ _ (by rw [coordHead_pivot,det_one]; exact one_ne_zero),
    literalHeadQuotient_split _ _ (by rw [coordHead_pivot,det_one]; exact one_ne_zero),hA,hY,?_⟩
  intro j
  change vecMul (scatter X (completion j)) F = _
  rw [scatter_loc X (.inr (.inr (.inr j))) (completion j) rfl]
  exact hO j

#print axioms pilot_exact_middle_chart
end
end RectangularH3.SmallWide.Split161.Pilot09
