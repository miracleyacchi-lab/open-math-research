import SplitOwner13Family164
import SplitPilotRawChart161

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split161.Pilot09
open Matrix Classical
noncomputable section

abbrev Address := Fin 40 ⊕ (Fin 39 ⊕ (Fin 40 ⊕ Fin 12))
def loc (h : Fin 6) : Address → ℕ
  | .inl j => 553+j.val
  | .inr (.inl j) => j.val
  | .inr (.inr (.inl j)) => 513+j.val
  | .inr (.inr (.inr j)) => 135+12*h.val+j.val

theorem loc_i (h₀ : Fin 6) : Function.Injective (loc h₀) := by
  have hh := h₀.isLt
  rintro (i | i | i | i) (j | j | j | j) h <;> simp only [loc] at h
  all_goals have hi := i.isLt; have hj := j.isLt
  all_goals try omega
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq]
  all_goals exact Fin.ext (by omega)

def scatter (h₀ : Fin 6) (X : Address → Fin 66 → ℂ) : ListOf 593 66 := by
  classical
  exact fun j => if h : ∃ a, loc h₀ a=j.val then X (Classical.choose h) else 0

theorem scatter_loc (h₀ : Fin 6) (X : Address → Fin 66 → ℂ) (a : Address) (j : Fin 593) (h : loc h₀ a=j.val) :
    scatter h₀ X j=X a := by
  have he : ∃ t, loc h₀ t=j.val := ⟨a,h⟩
  have ht : Classical.choose he=a := loc_i h₀ ((Classical.choose_spec he).trans h.symm)
  simp only [scatter,dif_pos he,ht]

def mark13 (h : Fin 6) (j : Fin 12) : Fin 593 :=
  ⟨135+12*h.val+j.val,by have := h.isLt; have := j.isLt; omega⟩

/-- Concrete middle mark specialization tying the seed, the 15 repair
rows and the 12 distinct completion marks to the two literal quotients. -/
theorem raw_family13 :
    ∃ (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66)
      (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
      (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
      , (∀ j, outPart E₂ j = right27 j) ∧ (∀ j, outPart E j = fixed j) ∧ ∀ h : Fin 6, ∃ (y : ListOf 593 66),
      let H := literalHeadQuotient E₁ (head14 y)
      let F := literalHeadQuotient E₂ (head0 y)
      QuotientSplit (head14 y) H ∧
      QuotientSplit (head0 y) F ∧
      owner13 y*H=seed ∧
      (∀ j : Repair13 h,
        vecMul (vecMul (coeff13 h E (owner13 y*H) j)
          (owner13 y)) F = axis (axes13 h (.inl j))) ∧
      (∀ j : Fin 12, vecMul (y (mark13 h j)) F = axis (axes13 h (.inr j))) := by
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
  obtain ⟨E,hE,hCoeff⟩ := same_frame_family13
  refine ⟨E₁,E₂,E,h₂,hE,fun h => ?_⟩
  obtain ⟨Y,O,hA,hY,hO⟩ := axes_for_family13 E hCoeff E₁ E₂ hd h
  let X : Address → Fin 66 → ℂ := Sum.elim (coordHead E₁) (Sum.elim (coordHead E₂) (Sum.elim Y O))
  let y := scatter h X
  have hA' : head14 y = coordHead E₁ := by
    ext i j
    exact congrFun (scatter_loc h X (.inl i) (lab roster (next donor) i) (by
      change 553+i.val=_
      exact (roster_number (next donor) i).symm)) j
  have hB' : head0 y = coordHead E₂ := by
    ext i j
    exact congrFun (scatter_loc h X (.inr (.inl i)) (lab roster 0 i) (by
      change i.val=(roster ⟨0,(i : Fin (m 0))⟩).val
      simpa only [show p 0=0 by decide,zero_add] using (roster_number 0 i).symm)) j
  have hY' : owner13 y = Y := by
    ext i j
    exact congrFun (scatter_loc h X (.inr (.inr (.inl i))) (lab roster donor i) (by
      exact (roster_number donor i).symm)) j
  refine ⟨y,?_⟩
  simp only [hA',hB',hY']
  refine ⟨literalHeadQuotient_split _ _ (by rw [coordHead_pivot,det_one]; exact one_ne_zero),
    literalHeadQuotient_split _ _ (by rw [coordHead_pivot,det_one]; exact one_ne_zero),hA,hY,?_⟩
  intro j
  change vecMul (scatter h X (mark13 h j)) F = _
  rw [scatter_loc h X (.inr (.inr (.inr j))) (mark13 h j) rfl]
  exact hO j

#print axioms raw_family13
end
end RectangularH3.SmallWide.Split164
