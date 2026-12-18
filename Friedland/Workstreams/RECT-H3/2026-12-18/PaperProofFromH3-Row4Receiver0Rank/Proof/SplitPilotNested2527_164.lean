import SplitOneDonor162
import SplitSuccessorUnits162
import SplitPilotNestedPoly162

namespace RectangularH3.SmallWide.Split164.Pilot2527
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split162
noncomputable section

abbrev RecFrame := Fin 39 ⊕ Fin 27 ≃ Fin 66
abbrev SuccFrame := Fin 40 ⊕ Fin 26 ≃ Fin 66
abbrev DonorFrame := Fin 26 ⊕ Fin 13 ≃ Fin 39

def succFrame (D : RecFrame) : SuccFrame :=
  (Equiv.sumComm (Fin 40) (Fin 26)).trans
    ((finSumFinEquiv : Fin 26 ⊕ Fin 40 ≃ Fin 66).trans
      ((finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66).symm.trans D))

theorem frame_disjoint (D : RecFrame) (i : Fin 26) (j : Fin 27) :
    outPart (succFrame D) i ≠ outPart D j := by
  intro h
  have hc := congrArg (finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (D.injective h)
  change ((finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    ((finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66).symm
      ((finSumFinEquiv : Fin 26 ⊕ Fin 40 ≃ Fin 66) (Sum.inl i)))) =
    (finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66) (Sum.inr j) at hc
  rw [Equiv.apply_symm_apply] at hc
  have he := congrArg Fin.val hc
  change i.val=39+j.val at he
  omega

def succRow (j : Fin 15) : Fin 40 := ⟨25+j.val,by omega⟩
def succAxis (j : Fin 15) : Fin 27 := ⟨12+j.val,by omega⟩

/-- The literal successor itself carries all 15 ordinary marks. Its
coordinate annihilator and the prescribed receiving frame are unchanged. -/
theorem successor_axes (D : RecFrame) (j : Fin 15) :
    vecMul (coordHead (b:=66) (s:=40) (succFrame D) (succRow j))
      (literalHeadQuotient D (coordHead (b:=66) (s:=39) D)) = axis (succAxis j) := by
  rw [coordHead_read (b:=66) (s:=39)]
  have h :
      succFrame D (.inl (succRow j))=outPart D (succAxis j) := by
    change D ((finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66).symm
      ((finSumFinEquiv : Fin 26 ⊕ Fin 40 ≃ Fin 66) (.inr (succRow j)))) =
      D (.inr (succAxis j))
    apply congrArg D
    apply (finSumFinEquiv : Fin 39 ⊕ Fin 27 ≃ Fin 66).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change 26+(25+j.val)=39+(12+j.val)
    omega
  funext i
  change axis (succFrame D (.inl (succRow j))) (outPart D i)=axis (succAxis j) i
  rw [h]
  simp [axis,(outPart D).injective.eq_iff]

def fixed : Fin 13 ↪ Fin 39 where
  toFun t := ⟨if t.val<11 then 14+t.val else t.val-11,by have := t.isLt; split <;> omega⟩
  inj' := by
    intro t u h
    have ht := t.isLt
    have hu := u.isLt
    have hh := congrArg Fin.val h
    change (if t.val<11 then 14+t.val else t.val-11)=
      (if u.val<11 then 14+u.val else u.val-11) at hh
    apply Fin.ext
    split at hh <;> split at hh <;> omega

def units (t : Fin 3) : Fin (1+t.val) ↪ Fin 39 where
  toFun j := ⟨21+t.val-j.val,by have := t.isLt; omega⟩
  inj' := by
    intro i j h
    have ht := t.isLt
    have hi := i.isLt
    have hj := j.isLt
    have hh := congrArg Fin.val h
    change 21+t.val-i.val=21+t.val-j.val at hh
    exact Fin.ext (by omega)

def survivors (t : Fin 3) : Fin (6-t.val) ↪ Fin 13 where
  toFun j := ⟨7+t.val+j.val,by have ht := t.isLt; have hj := j.isLt; omega⟩
  inj' := by intro i j h; exact Fin.ext (by have hh := congrArg Fin.val h; change 7+t.val+i.val=7+t.val+j.val at hh; omega)

def seed : Matrix (Fin 39) (Fin 26) ℂ := fun i j => (i.val:ℂ)^j.val

theorem seed_det (e : Fin 26 ↪ Fin 39) : (seed.submatrix e id).det≠0 := by
  let x : Fin 39 → ℂ := fun i => i.val
  have h : Function.Injective x := fun i j hw => Fin.ext (Nat.cast_injective hw)
  change (Matrix.vandermonde (x ∘ e)).det≠0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (h.comp e.injective)

abbrev Rows (t : Fin 3) := Fin (1+t.val) ⊕ Fin (6-t.val)
abbrev Plain := Fin 5 ⊕ Fin 15

def coeff (t : Fin 3) (E : DonorFrame) (X : Matrix (Fin 39) (Fin 26) ℂ) :
    Rows t → Fin 39 → ℂ :=
  Sum.elim (fun j => Pi.single (units t j) 1)
    (fun j => coreMask 14 (donorFrame E X (survivors t j)))

def seven (t : Fin 3) : Rows t ≃ Fin 7 :=
  (finSumFinEquiv : Rows t ≃ Fin ((1+t.val)+(6-t.val))).trans
    (finCongr (by have := t.isLt; omega))

def seats (t : Fin 3) : Rows t ⊕ Plain ≃ Fin 27 :=
  (Equiv.sumCongr (seven t) (finSumFinEquiv : Plain ≃ Fin 20)).trans finSumFinEquiv

theorem seats_successor (t : Fin 3) (j : Fin 15) :
    seats t (.inr (.inr j))=succAxis j := by
  apply Fin.ext
  change 7+(5+j.val)=12+j.val
  omega

theorem fixed_donor12_coeff :
    ∃ E : DonorFrame, (∀ j, outPart E j=fixed j) ∧
      ∀ t,LinearIndependent ℂ (coeff t E seed) := by
  let C : Fin 13 ↪ Fin 39 := Fin.castLEEmb (by decide)
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) fixed
  obtain ⟨E₀,hE₀⟩ := packet_pivot_equiv97 (show 26+13=39 by decide) C
  refine ⟨E,hE,fun t => slot_fixed_frame_independent seed E E₀ (seed_det _) (seed_det _)
    14 ?_ (units t) ?_ (survivors t)⟩
  · intro j
    rw [hE₀]
    change j.val<14
    exact j.isLt.trans (by decide)
  · intro j
    change 14≤21+t.val-j.val
    have hj := j.isLt
    omega

def completion (t : Fin 3) (i : Fin 5) : Fin 593 :=
  ⟨385+5*t.val+i.val,by have ht := t.isLt; have hi := i.isLt; omega⟩

abbrev Address := Fin 40 ⊕ (Fin 39 ⊕ (Fin 39 ⊕ Fin 5))

def loc (t : Fin 3) : Address → ℕ
  | .inl j => 513+j.val
  | .inr (.inl j) => j.val
  | .inr (.inr (.inl j)) => 474+j.val
  | .inr (.inr (.inr j)) => (completion t j).val

theorem loc_i (t : Fin 3) : Function.Injective (loc t) := by
  rintro (i | i | i | i) (j | j | j | j) h <;>
    simp only [loc,completion] at h
  all_goals have ht := t.isLt; have hi := i.isLt; have hj := j.isLt
  all_goals try omega
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq]
  all_goals exact Fin.ext (by omega)

def scatter (t : Fin 3) (X : Address → Fin 66 → ℂ) : ListOf 593 66 := by
  classical
  exact fun j => if h : ∃ a, loc t a=j.val then X (Classical.choose h) else 0

theorem scatter_at (t : Fin 3) (X : Address → Fin 66 → ℂ)
    (a : Address) (j : Fin 593) (h : loc t a=j.val) :
    scatter t X j=X a := by
  have he : ∃ z, loc t z=j.val := ⟨a,h⟩
  have hz : Classical.choose he=a := loc_i t ((Classical.choose_spec he).trans h.symm)
  simp only [scatter,dif_pos he,hz]

abbrev owner12 (y : ListOf 593 66) : Matrix (Fin 39) (Fin 66) ℂ := labels y (lab roster 12)
abbrev owner13 (y : ListOf 593 66) : Matrix (Fin 40) (Fin 66) ℂ := labels y (lab roster 13)
abbrev owner0 (y : ListOf 593 66) : Matrix (Fin 39) (Fin 66) ℂ := labels y (lab roster 0)

/-- Every prescribed raw receiver frame admits the three actual nested
seat witnesses individually, with one fixed complementary successor
chart and donor pivot frame. For each seat its twelve independently
variable rows complement the same fifteen literal successor marks. -/
theorem exact_2527_charts (D : RecFrame) :
    ∃ E : DonorFrame, (∀ j, outPart E j=fixed j) ∧
    ∀ t : Fin 3, ∃ y : ListOf 593 66,
      let H := literalHeadQuotient (succFrame D) (owner13 y)
      let F := literalHeadQuotient D (owner0 y)
      owner13 y=coordHead (b:=66) (s:=40) (succFrame D) ∧ owner0 y=coordHead (b:=66) (s:=39) D ∧
      owner12 y*H=seed ∧
      (∀ j : Rows t, vecMul (vecMul (coeff t E (owner12 y*H) j) (owner12 y)) F =
        axis (seats t (.inl j))) ∧
      (∀ j : Fin 5, vecMul (y (completion t j)) F=axis (seats t (.inr (.inl j)))) ∧
      (∀ j : Fin 15, vecMul (owner13 y (succRow j)) F=axis (seats t (.inr (.inr j)))) := by
  obtain ⟨E,hE,hcoeff⟩ := fixed_donor12_coeff
  refine ⟨E,hE,fun t => ?_⟩
  let H := literalHeadQuotient (succFrame D) (coordHead (b:=66) (s:=40) (succFrame D))
  let F := literalHeadQuotient D (coordHead (b:=66) (s:=39) D)
  obtain ⟨Y,O,hA,hY,hO⟩ := one_donor_projected_axes H F
    (two_coordinate_quotients_onto (b:=66) (s:=40) (t:=39) (succFrame D) D (frame_disjoint D))
      seed (coeff t E) (hcoeff t) (seats t)
  let X : Address → Fin 66 → ℂ :=
    Sum.elim (coordHead (b:=66) (s:=40) (succFrame D)) (Sum.elim (coordHead (b:=66) (s:=39) D) (Sum.elim Y (O ∘ Sum.inl)))
  let y := scatter t X
  have h13 : owner13 y=coordHead (b:=66) (s:=40) (succFrame D) := by
    ext i j
    exact congrFun (scatter_at t X (.inl i) (lab roster 13 i) (by
      change 513+i.val=_
      exact (roster_number 13 i).symm)) j
  have h0 : owner0 y=coordHead (b:=66) (s:=39) D := by
    ext i j
    exact congrFun (scatter_at t X (.inr (.inl i)) (lab roster 0 i) (by
      change i.val=(roster ⟨0,(i : Fin (m 0))⟩).val
      simpa only [show p 0=0 by decide,zero_add] using (roster_number 0 i).symm)) j
  have h12 : owner12 y=Y := by
    ext i j
    exact congrFun (scatter_at t X (.inr (.inr (.inl i))) (lab roster 12 i) (by
      exact (roster_number 12 i).symm)) j
  refine ⟨y,?_⟩
  simp only [h13,h0,h12]
  refine ⟨True.intro,True.intro,hA,hY,?_,?_⟩
  · intro j
    change vecMul (scatter t X (completion t j)) F = _
    rw [scatter_at t X (.inr (.inr (.inr j))) (completion t j) rfl]
    exact hO (.inl j)
  · intro j
    rw [seats_successor]
    exact successor_axes D j

#print axioms successor_axes
#print axioms fixed_donor12_coeff
#print axioms exact_2527_charts
end
end RectangularH3.SmallWide.Split164.Pilot2527
