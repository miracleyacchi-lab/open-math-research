import FBV4GlobalPolynomialsV6_2039
/- Exact GLOBAL mark/B-cell facts moved from the pending pair coordinate map
   and physical private labels into an independent early module. No local
   template or actual ordered pair assumption is needed by these facts.
   All seven declaration statements and proof bodies kept byte-identical. -/
namespace RectangularH3.FBOriginalV24
noncomputable section
def v4BlockMark (c:Fin 3) (i:V4BlockIndex c):Option (Fin 6):=
  if h:i.val<6 then some ⟨i.val,h⟩ else none

theorem v4mark_block_read (c:Fin 3) (i:Fin 6):
    v4BlockMark c (v4markBlock c i)=some i:=by
  simp [v4BlockMark,v4markBlock,i.isLt]

theorem v4mark_of_block (c:Fin 3) (i:V4BlockIndex c):
    (v4block c i).marked=1 ↔ ∃ s:Fin 6,v4markBlock c s=i:=by
  constructor
  · intro h
    have hi:i.val<6:=by
      by_contra hn
      simp [v4block,hn] at h
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · rintro ⟨s,rfl⟩
    simp [v4block,v4markBlock,s.isLt]

theorem v4BCell_mark_read (c:Fin 3) (s:Fin 6):
    v4BEquiv c (v4markB c s)=v4axisB c (.inl s):=rfl

section MarkOfBlock
local notation "MK" => Fin 6
variable (c:Fin 3)
def v4MarkOfBlock (z:V4BlockIndex c) (h:(v4block c z).marked=1):MK:=
  ⟨z.val,by by_contra hn;simp [v4block,hn] at h⟩
theorem v4markOfBlock_eq (z:V4BlockIndex c) (h:(v4block c z).marked=1):
    v4markBlock c (v4MarkOfBlock c z h)=z:=Fin.ext rfl
theorem v4markOfBlock_read (z:V4BlockIndex c) (h:(v4block c z).marked=1):
    v4BlockMark c z=some (v4MarkOfBlock c z h):=by
  have hz:z.val<6:=(v4MarkOfBlock c z h).isLt
  unfold v4BlockMark
  rw [dif_pos hz]
  exact congrArg some (Fin.ext rfl)

end MarkOfBlock
#print axioms v4BlockMark
#print axioms v4mark_block_read
#print axioms v4mark_of_block
#print axioms v4BCell_mark_read
#print axioms v4MarkOfBlock
#print axioms v4markOfBlock_eq
#print axioms v4markOfBlock_read
end
end RectangularH3.FBOriginalV24
