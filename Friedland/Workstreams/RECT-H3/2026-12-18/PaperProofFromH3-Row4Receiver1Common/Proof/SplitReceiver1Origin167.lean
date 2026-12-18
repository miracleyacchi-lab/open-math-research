import SplitReceiver1Nested167
import SplitFixedPhysical161
import SplitTicket159
import SplitOrdinary161

namespace RectangularH3.SmallWide.Split167
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split161
noncomputable section

def evalAt (i : Fin 15) (hf : core i+tails i≤m i) (t : Fin (tails i)) : Fin (m i) :=
  tailTicketEvaluation hf t

def earlierAt (i : Fin 15) (hf : core i+tails i≤m i) (t : Fin (tails i))
    (j : Fin t.val) : Fin (m i) :=
  segmentEmbedding (show core i+t.val≤m i by have := t.isLt; omega) j

private theorem fixed_earlier_cover (i : Fin 15) {d : ℕ}
    (hf : core i+tails i≤m i) (hq : tails i≤d)
    (E : Fin (66-m (next i)) ⊕ Fin d ≃ Fin (m i))
    (hE : ∀ j, j.val<tails i → (outPart E j).val=core i+j.val)
    (t : Fin (tails i)) (l : Fin (m i)) (n : ℕ) (V : Coords 15)
    (hr : tailRoleFrom roster address i (evalAt i hf t) l=.tail n V) (hn : n<t.val+1) :
    ∃ k : Fin d,k.val<t.val ∧ outPart E k=l := by
  obtain ⟨u,hu⟩ := literal_tail_ticket_earlier roster core tails paint i hf t l n V hr hn
  have hu' := u.isLt
  have ht := t.isLt
  let k : Fin d := ⟨u.val,by omega⟩
  refine ⟨k,hu',Fin.ext ?_⟩
  exact (hE k (by change u.val<tails i; omega)).trans hu.symm

/-- Receiver-independent structural origin of a surviving core
combination in one fixed all-tail frame. All actually earlier marks
are killed, including those whose pure row goes to another receiver. -/
theorem fixed_tail_core_origin (i g : Fin 15) {d : ℕ}
    (hf : core i+tails i≤m i) (hq : tails i≤d)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (66-m (next i)) ⊕ Fin d ≃ Fin (m i))
    (hE : ∀ j, j.val<tails i → (outPart E j).val=core i+j.val)
    (t : Fin (tails i)) (k : Fin d) (hk : t.val≤k.val)
    (hink : paint i (evalAt i hf t)=g) :
    box (axis g)
      (vecMul (coreMask (core i) (donorFrame E
        (labels y (lab roster i)*H) k)) (labels y (lab roster i)))
      (z (lab roster i (evalAt i hf t))) ∈ sameRaw roster next address y z := by
  have hi : address.ink (lab roster i (evalAt i hf t))=axis g := by
    change (withSplitAddress roster core tails paint).ink (roster ⟨i,evalAt i hf t⟩)=_
    rw [split_paint_at,hink]
  rw [← hi]
  apply literal_fixed_core roster next address y z i (evalAt i hf t) H hH E k
    (t.val+1) (core i) (literal_tail_ticket_eval roster core tails paint i hf t)
  · intro l
    exact literal_tail_ticket_core_mask roster core tails paint i hf t l
  · intro l n V hr hn
    obtain ⟨j,hj,he⟩ := fixed_earlier_cover i hf hq E hE t l n V hr hn
    refine ⟨j,he,fun h => ?_⟩
    exact (not_lt_of_ge hk) (h ▸ hj)

theorem fixed_tail_earlier_origin (i g : Fin 15) {d : ℕ}
    (hf : core i+tails i≤m i) (hq : tails i≤d)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next i))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next i))) H)
    (E : Fin (66-m (next i)) ⊕ Fin d ≃ Fin (m i))
    (hE : ∀ j, j.val<tails i → (outPart E j).val=core i+j.val)
    (hdet : ((labels y (lab roster i)*H).submatrix (inPart E) id).det≠0)
    (t : Fin (tails i)) (j : Fin t.val) (hink : paint i (earlierAt i hf t j)=g) :
    box (axis g) (y (lab roster i (earlierAt i hf t j)))
      (z (lab roster i (evalAt i hf t))) ∈ sameRaw roster next address y z := by
  have ht := t.isLt
  have hj := j.isLt
  let k : Fin d := ⟨j.val,by omega⟩
  have he : outPart E k=earlierAt i hf t j := by
    apply Fin.ext
    exact hE k (by change j.val<tails i; omega)
  have hr : tailRoleFrom roster address i (evalAt i hf t) (earlierAt i hf t j)=
      .tail (j.val+1) (axis (paint i (earlierAt i hf t j))) :=
    literal_tail_ticket_role roster core tails paint i hf t j
  have hr' : tailRoleFrom roster address i (evalAt i hf t) (outPart E k)=
      .tail (j.val+1) (axis g) := by rw [he,hr,hink]
  have hrow := literal_selected_earlier roster next address y z i (evalAt i hf t)
    H hH E k hdet (t.val+1) (j.val+1) (axis g)
    (literal_tail_ticket_eval roster core tails paint i hf t) (by omega) hr' (by
      intro l n V hr hn
      obtain ⟨r,_,he⟩ := fixed_earlier_cover i hf hq E hE t l n V hr (by omega)
      exact ⟨r,he⟩)
  rwa [he] at hrow

theorem free14_places_tail (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (j : Fin 13) (h : j.val<12) :
    (outPart E j).val=14+j.val := by
  rw [hE]
  change (if j.val<12 then 14+j.val else j.val-12)=_
  rw [if_pos h]

theorem free13_places_tail (E : D13) (hE : ∀ j,outPart E j=free13 j)
    (j : Fin 14) (h : j.val<10) :
    (outPart E j).val=15+j.val := by
  rw [hE]
  change (if j.val<10 then 15+j.val else j.val-10)=_
  rw [if_pos h]

private theorem paint14_early (t : Fin (m 14))
    (h : 14≤t.val ∧ t.val<20 ∨ t.val=23) : paint 14 t=1 := by
  suffices hh : ∀ t : Fin (m 14), (14≤t.val ∧ t.val<20 ∨ t.val=23) → paint 14 t=1 from hh t h
  decide +kernel

private theorem paint13_late (t : Fin (m 13))
    (h : 21≤t.val ∧ t.val<25) : paint 13 t=1 := by
  suffices hh : ∀ t : Fin (m 13), (21≤t.val ∧ t.val<25) → paint 13 t=1 from hh t h
  decide +kernel

/-- The six prefix tickets and exceptional owner-14 ticket share this
structural origin; the exceptional evaluation is at local mark 23. -/
theorem middle_core14_origin
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 27) ℂ) (hH : QuotientSplit (labels y (lab roster 0)) H)
    (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (t : Fin (tails 14)) (ht : t.val<6 ∨ t.val=9)
    (j : Fin 13) (hj : t.val≤j.val) :
    box (axis (1:Fin 15))
      (vecMul (coreMask 14 (donorFrame E (labels y (lab roster 14)*H) j)) (labels y (lab roster 14)))
      (z (lab roster 14 (evalAt 14 (by decide) t))) ∈ sameRaw roster next address y z := by
  refine fixed_tail_core_origin 14 1 (by decide) (by decide) y z H hH E
    (free14_places_tail E hE) t j hj ?_
  apply paint14_early
  change 14≤14+t.val ∧ 14+t.val<20 ∨ 14+t.val=23
  omega

theorem middle_core13_origin
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ) (hH : QuotientSplit (labels y (lab roster 14)) H)
    (E : D13) (hE : ∀ j,outPart E j=free13 j)
    (t : Fin (tails 13)) (ht : 6≤t.val)
    (j : Fin 14) (hj : t.val≤j.val) :
    box (axis (1:Fin 15))
      (vecMul (coreMask 15 (donorFrame E (labels y (lab roster 13)*H) j)) (labels y (lab roster 13)))
      (z (lab roster 13 (evalAt 13 (by decide) t))) ∈ sameRaw roster next address y z := by
  refine fixed_tail_core_origin 13 1 (by decide) (by decide) y z H hH E
    (free13_places_tail E hE) t j hj ?_
  apply paint13_late
  change 21≤15+t.val ∧ 15+t.val<25
  have ht' := t.isLt
  change t.val<10 at ht'
  omega


/-- Pure earlier products of the receiver-1 prefix and exceptional
owner-14 tickets. All six possible earlier delivered marks are in the
same physical fixed tail frame even at the late exceptional evaluation. -/
theorem middle_earlier14_origin
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 27) ℂ) (hH : QuotientSplit (labels y (lab roster 0)) H)
    (E : D14) (hE : ∀ j,outPart E j=free14 j)
    (hd : ((labels y (lab roster 14)*H).submatrix (inPart E) id).det≠0)
    (t : Fin (tails 14)) (j : Fin t.val) (hj : j.val<6) :
    box (axis (1:Fin 15)) (y (lab roster 14 (earlierAt 14 (by decide) t j)))
      (z (lab roster 14 (evalAt 14 (by decide) t))) ∈ sameRaw roster next address y z := by
  refine fixed_tail_earlier_origin 14 1 (by decide) (by decide) y z H hH E
    (free14_places_tail E hE) hd t j ?_
  apply paint14_early
  change 14≤14+j.val ∧ 14+j.val<20 ∨ 14+j.val=23
  omega

theorem middle_earlier13_origin
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ) (hH : QuotientSplit (labels y (lab roster 14)) H)
    (E : D13) (hE : ∀ j,outPart E j=free13 j)
    (hd : ((labels y (lab roster 13)*H).submatrix (inPart E) id).det≠0)
    (t : Fin (tails 13)) (j : Fin t.val) (hj : 6≤j.val) :
    box (axis (1:Fin 15)) (y (lab roster 13 (earlierAt 13 (by decide) t j)))
      (z (lab roster 13 (evalAt 13 (by decide) t))) ∈ sameRaw roster next address y z := by
  refine fixed_tail_earlier_origin 13 1 (by decide) (by decide) y z H hH E
    (free13_places_tail E hE) hd t j ?_
  apply paint13_late
  change 21≤15+j.val ∧ 15+j.val<25
  have ht := t.isLt
  have hj' := j.isLt
  change t.val<10 at ht
  omega

#print axioms middle_earlier14_origin
#print axioms middle_earlier13_origin

#print axioms fixed_tail_core_origin
#print axioms fixed_tail_earlier_origin
#print axioms middle_core14_origin
#print axioms middle_core13_origin
end
end RectangularH3.SmallWide.Split167
