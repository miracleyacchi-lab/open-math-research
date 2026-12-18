import SplitOwner13Origin164

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161
open Matrix
noncomputable section

theorem actual_earlier13 (h : Fin 6) (u : Fin h.val)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next donor))) H)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (hE : ∀ j,outPart E j=fixed j)
    (hd : ((labels y (lab roster donor)*H).submatrix (inPart E) id).det≠0) :
    box (axis 0) (y (lab roster donor (tag13 ⟨u.val,by have := u.isLt; omega⟩)))
      (z (lab roster donor (tag13 h))) ∈ sameRaw roster next address y z := by
  let q : Fin 14 := ⟨u.val,by have := u.isLt; omega⟩
  let t : Fin 6 := ⟨u.val,by have := u.isLt; omega⟩
  have hq : outPart E q=tag13 t :=
    Fin.ext (out13 E hE q (by have := u.isLt; change u.val<10; omega))
  have ht : tailRoleFrom roster address donor (tag13 h) (tag13 t) = .tail (u.val+1) (axis 0) := by
    have hr := literal_tail_ticket_role roster core tails paint donor
      (show core donor+tails donor≤m donor by decide) (ntail h) u
    have hpaint : paint donor (tag13 t)=0 := paint13 t
    change tailRoleFrom roster address donor (tag13 h) (tag13 t) =
      .tail (u.val+1) (axis (paint donor (tag13 t))) at hr
    exact hr.trans (by rw [hpaint])
  change box (axis 0) (y (lab roster donor (tag13 t))) (z (lab roster donor (tag13 h))) ∈ _
  rw [← hq]
  apply literal_selected_earlier roster next address y z donor (tag13 h) H hH E q hd
    (h.val+1) (u.val+1) (axis 0) (htail13 h) (by omega)
  · exact (congrArg (tailRoleFrom roster address donor (tag13 h)) hq).trans ht
  · intro l n V hr hn
    obtain ⟨j,hj⟩ := earlier13 h l n V hr (by omega)
    let k : Fin 14 := ⟨j.val,by have := j.isLt; omega⟩
    refine ⟨k,Fin.ext ?_⟩
    exact (out13 E hE k (by have := j.isLt; change j.val<10; omega)).trans hj.symm

#print axioms actual_earlier13
end
end RectangularH3.SmallWide.Split164
