import TwoTicketShared186

namespace RectangularH3.SmallWide.Split188.Seat36
open RectangularH3.SmallWide.Split186

def receiver (i : Fin 42) : Fin 722 :=
  ⟨42+i.val, by have hi := i.isLt; omega⟩

def er : Fin 71 ≃ Fin 42 ⊕ Fin 29 := (finSumFinEquiv (m:=42) (n:=29)).symm

def pure (i : Fin 25) : Fin 722 :=
  (#[719,708,709,710,711,712,713,714,678,671,672,673,674,675,676,677,
      539,540,541,542,543,544,545,546,547] : Array (Fin 722))[i.val]!

def ticket16 : TicketChart 722 71 3 where
  n := 43
  s := 42
  l := 29
  d := 14
  e := 11
  t := 29
  owner i := ⟨679+i.val,by have hi := i.isLt; omega⟩
  succ i := ⟨i.val,by have hi := i.isLt; omega⟩
  es := (finSumFinEquiv (m:=42) (n:=29)).symm
  ed := (finSumFinEquiv (m:=29) (n:=14)).symm
  et := (finSumFinEquiv (m:=11) (n:=3)).symm
  earlier i := ⟨29+i.val,by have hi := i.isLt; omega⟩
  core i := ⟨i.val,by have hi := i.isLt; omega⟩

def ticket15 : TicketChart 722 71 1 where
  n := 42
  s := 43
  l := 28
  d := 14
  e := 13
  t := 28
  owner i := ⟨637+i.val,by have hi := i.isLt; omega⟩
  succ i := ⟨679+i.val,by have hi := i.isLt; omega⟩
  es := (finSumFinEquiv (m:=43) (n:=28)).symm
  ed := (finSumFinEquiv (m:=28) (n:=14)).symm
  et := (finSumFinEquiv (m:=13) (n:=1)).symm
  earlier i := ⟨28+i.val,by have hi := i.isLt; omega⟩
  core i := ⟨i.val,by have hi := i.isLt; omega⟩

private def orderForward (i : Fin 29) : Fin 29 :=
  (#[0,1,2,3,4,5,6,7,25,26,27,8,9,10,11,12,13,14,15,28,
    16,17,18,19,20,21,22,23,24] : Array (Fin 29))[i.val]!

private def orderInverse (i : Fin 29) : Fin 29 :=
  (#[0,1,2,3,4,5,6,7,11,12,13,14,15,16,17,18,20,21,22,23,
    24,25,26,27,28,8,9,10,19] : Array (Fin 29))[i.val]!

def orderPerm : Fin 29 ≃ Fin 29 where
  toFun := orderForward
  invFun := orderInverse
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def order : Fin 29 ≃ Fin 25 ⊕ (Fin 3 ⊕ Fin 1) :=
  orderPerm.trans ((finSumFinEquiv (m:=25) (n:=4)).symm.trans (Equiv.sumCongr (.refl _) (finSumFinEquiv (m:=3) (n:=1)).symm))

/-- The modular archive uses the two blocks in distinct original rows. -/
theorem order_combo :
    order 8 = .inr (.inl 0) ∧ order 9 = .inr (.inl 1) ∧
    order 10 = .inr (.inl 2) ∧ order 19 = .inr (.inr 0) := by decide +kernel

#print axioms order_combo
end RectangularH3.SmallWide.Split188.Seat36
