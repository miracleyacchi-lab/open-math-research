import SplitPilotNested2527_164
import SplitOrdinary161

namespace RectangularH3.SmallWide.Split164.Pilot2527
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split161
noncomputable section

def at12 (t : Fin 3) : Fin (tails (12:Fin 15)) :=
  ⟨7+t.val,by have ht := t.isLt; change 7+t.val<11; omega⟩
def eval12 (t : Fin 3) : Fin (m (12:Fin 15)) :=
  tailTicketEvaluation (w:=core 12) (q:=tails 12) (m:=m 12) (by decide) (at12 t)

theorem eval12_val (t : Fin 3) : (eval12 t).val=21+t.val := by
  change 14+(7+t.val)=21+t.val
  omega
theorem eval12_raw (t : Fin 3) : (lab roster 12 (eval12 t)).val=495+t.val := by
  change (roster ⟨12,eval12 t⟩).val=_
  rw [roster_number,eval12_val]
  change 474+(21+t.val)=495+t.val
  omega

private theorem paint_late12 :
    ∀ (i : Fin (m (12:Fin 15))), (21 ≤ i.val ∧ i.val ≤ 23) → paint 12 i=0 := by decide +kernel

theorem ink12 (t : Fin 3) : address.ink (lab roster 12 (eval12 t))=axis 0 := by
  change (withSplitAddress roster core tails paint).ink (roster ⟨12,eval12 t⟩)=axis 0
  rw [split_paint_at,paint_late12]
  rw [eval12_val]
  have ht := t.isLt
  omega

theorem tail12 (t : Fin 3) : address.tail (lab roster 12 (eval12 t))=some (8+t.val) := by
  change (withSplitAddress roster core tails paint).tail (roster ⟨12,eval12 t⟩)=_
  have ht := t.isLt
  have he : core 12≤(eval12 t).val ∧ (eval12 t).val<core 12+tails 12 := by
    rw [eval12_val]; change 14≤21+t.val ∧ 21+t.val<25; omega
  rw [split_tail_at,if_pos he,eval12_val]
  change some (21+t.val-14+1)=some (8+t.val)
  congr 1
  omega

theorem cover12 (t : Fin 3) (E : DonorFrame) (hE : ∀ j,outPart E j=fixed j)
    (l : Fin (m (12:Fin 15))) (n : ℕ) (V : Coords 15)
    (hr : tailRoleFrom roster address 12 (eval12 t) l=.tail n V) (hn : n<8+t.val) :
    ∃ j : Fin 13, j.val<7+t.val ∧ outPart E j=l := by
  have hh : n<(at12 t).val+1 := by have ht := t.isLt; change n<7+t.val+1; omega
  have hr' : (withSplitAddress roster core tails paint).atTail
      (roster ⟨12,eval12 t⟩) (roster ⟨12,l⟩)=.tail n V := hr
  obtain ⟨u,hu⟩ := literal_tail_ticket_earlier roster core tails paint 12
     (by decide) (at12 t) l n V hr' hh
  have ht := t.isLt
  have hU : u.val<7+t.val := u.isLt
  let j : Fin 13 := ⟨u.val,by omega⟩
  refine ⟨j,hU,?_⟩
  rw [hE]
  apply Fin.ext
  change (if u.val<11 then 14+u.val else u.val-11)=l.val
  rw [if_pos (by omega)]
  exact hu.symm

/-- Literal donor-12 masked frame rows in all three consecutive seats,
for every raw mark tuple satisfying the same successor quotient gate. -/
theorem donor12_actual_core
    (t : Fin 3) (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ) (hH : QuotientSplit (owner13 y) H)
    (E : DonorFrame) (hE : ∀ j,outPart E j=fixed j)
    (j : Fin (6-t.val)) :
    box (axis 0)
      (vecMul (coeff t E (owner12 y*H) (.inr j)) (owner12 y))
      (z (lab roster 12 (eval12 t))) ∈ sameRaw roster next address y z := by
  rw [← ink12 t]
  apply literal_fixed_core roster next address y z 12 (eval12 t) H hH E
    (survivors t j) (8+t.val) 14 (tail12 t)
  · intro l
    exact literal_tail_ticket_core_mask roster core tails paint 12 (by decide) (at12 t) l
  · intro l n V hr hn
    obtain ⟨i,hi,hit⟩ := cover12 t E hE l n V hr hn
    refine ⟨i,hit,?_⟩
    intro e
    have he := congrArg Fin.val e
    change i.val=7+t.val+j.val at he
    omega

/-- The earlier two pure units are genuine earlier-tail rows, not
arbitrary unit rows inserted by the numerical budget. -/
theorem donor12_actual_earlier
    (t : Fin 3) (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ) (hH : QuotientSplit (owner13 y) H)
    (E : DonorFrame) (hE : ∀ j,outPart E j=fixed j)
    (hp : ((owner12 y*H).submatrix (inPart E) id).det≠0)
    (j : Fin (1+t.val)) (hj : 0<j.val) :
    box (axis 0)
      (vecMul (coeff t E (owner12 y*H) (.inl j)) (owner12 y))
      (z (lab roster 12 (eval12 t))) ∈ sameRaw roster next address y z := by
  have ht := t.isLt
  have hJ := j.isLt
  let sel : Fin 13 := ⟨7+t.val-j.val,by omega⟩
  have hsel : outPart E sel=units t j := by
    rw [hE]
    apply Fin.ext
    change (if 7+t.val-j.val<11 then 14+(7+t.val-j.val) else 7+t.val-j.val-11)=21+t.val-j.val
    rw [if_pos (by omega)]
    omega
  have hu : (units t j).val=21+t.val-j.val := rfl
  change box (axis 0) (vecMul (Pi.single (units t j) 1) (owner12 y))
    (z (lab roster 12 (eval12 t))) ∈ _
  rw [Matrix.single_one_vecMul,← hsel]
  change box (axis 0) (y (lab roster 12 (outPart E sel)))
    (z (lab roster 12 (eval12 t))) ∈ _
  apply literal_selected_earlier roster next address y z 12 (eval12 t) H hH E sel hp
    (8+t.val) (sel.val+1) (axis 0) (tail12 t) (by change 7+t.val-j.val+1<8+t.val; omega)
  · change tailRoleFrom roster address 12 (eval12 t) (outPart E sel)=.tail (sel.val+1) (axis 0)
    rw [hsel]
    change (withSplitAddress roster core tails paint).atTail
      (roster ⟨12,eval12 t⟩) (roster ⟨12,units t j⟩)=.tail (sel.val+1) (axis 0)
    have hd : units t j≠eval12 t := by
      intro h
      have he := congrArg Fin.val h
      rw [hu,eval12_val] at he
      omega
    have htail : core 12≤(eval12 t).val ∧ (eval12 t).val<core 12+tails 12 := by
      rw [eval12_val]; change 14≤21+t.val ∧ 21+t.val<25; omega
    have hut : core 12≤(units t j).val ∧ (units t j).val<core 12+tails 12 := by
      rw [hu]; change 14≤21+t.val-j.val ∧ 21+t.val-j.val<25; omega
    have hpaint : paint 12 (units t j)=0 := paint_late12 _ (by rw [hu]; omega)
    rw [split_earlier_tail_role_read _ _ _ _ _ _ _ hd htail hut]
    change (TailRole.tail ((units t j).val-14+1) (axis (paint 12 (units t j))))=
      .tail (7+t.val-j.val+1) (axis 0)
    rw [hpaint,hu]
    congr 1
    omega
  · intro l n V hr hn
    obtain ⟨i,_,hi⟩ := cover12 t E hE l n V hr (by change n≤7+t.val-j.val+1 at hn; omega)
    exact ⟨i,hi⟩

#print axioms donor12_actual_core
#print axioms donor12_actual_earlier
end
end RectangularH3.SmallWide.Split164.Pilot2527
