import G29FullPair1011LiteralRows
namespace RectangularH3.External.G29.FullPair1011
open RectangularH3.Packet Matrix
noncomputable section

def ownerRole (s : Fin 2) (i : Fin 9) : Fin 18 :=
  ⟨9*s.val+i.val,by have := s.isLt; have := i.isLt; omega⟩

def originalOwnerLabel (s : Fin 2) (i : Fin 9) : Fin 608 :=
  labOf ⟨(ownerRole s i).val, by have := (ownerRole s i).isLt; omega⟩

theorem originalOwner (s : Fin 2) (i : Fin 9) :
    owner (originalOwnerLabel s i)=axisOfSide s := by
  unfold originalOwnerLabel
  rw [ownerRoles]
  apply Fin.ext
  have hs := s.isLt
  have hi := i.isLt
  by_cases h : s.val=0
  · have he : (ownerRole s i).val<9 := by change 9*s.val+i.val<9; omega
    simp [he,axisOfSide,h]
  · have he : ¬ (ownerRole s i).val<9 := by change ¬ 9*s.val+i.val<9; omega
    simp [he,axisOfSide,show s.val=1 by omega]

def armXRow (s : Fin 2) (i : Fin 9) (u : Fin 25) : WideRow 608 25 47 75 :=
  ((.inr u,.inl (originalOwnerLabel s i)),axis (axisOfSide s))
def armYRow (s : Fin 2) (i : Fin 9) (v : Fin 47) : WideRow 608 25 47 75 :=
  ((.inl (originalOwnerLabel s i),.inr v),axis (axisOfSide s))

theorem armX_allowed (P : ListOf 608 75) (s : Fin 2) (i : Fin 9) (u : Fin 25) :
    WideBlockAllowed owner P exp01 (armXRow s i u) := by
  unfold armXRow
  rw [← originalOwner s i]
  exact .first _ _
theorem armY_allowed (P : ListOf 608 75) (s : Fin 2) (i : Fin 9) (v : Fin 47) :
    WideBlockAllowed owner P exp01 (armYRow s i v) := by
  unfold armYRow
  rw [← originalOwner s i]
  exact .second _ _

#print axioms originalOwner
#print axioms armX_allowed
#print axioms armY_allowed
end
end RectangularH3.External.G29.FullPair1011
