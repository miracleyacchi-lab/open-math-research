import Seat36Order188
import Seat37Numeric194

namespace RectangularH3.SmallWide.Split188.Seat37
open Matrix RectangularH3.SmallWide.Split186

def ticket16 : TicketChart 722 71 1 where
  n := 43
  s := 42
  l := 29
  d := 14
  e := 13
  t := 29
  owner := Seat36.ticket16.owner
  succ := Seat36.ticket16.succ
  es := Seat36.ticket16.es
  ed := Seat36.ticket16.ed
  et := (finSumFinEquiv (m:=13) (n:=1)).symm
  earlier i := ⟨29+i.val, by have hi:=i.isLt; omega⟩
  core := Seat36.ticket16.core

def ticket15 : TicketChart 722 71 2 where
  n := 42
  s := 43
  l := 28
  d := 14
  e := 12
  t := 28
  owner := Seat36.ticket15.owner
  succ := Seat36.ticket15.succ
  es := Seat36.ticket15.es
  ed := Seat36.ticket15.ed
  et := (finSumFinEquiv (m:=12) (n:=2)).symm
  earlier i := ⟨28+i.val, by have hi:=i.isLt; omega⟩
  core := Seat36.ticket15.core

def pure (i : Fin 26) : Fin 722 :=
  (#[721,708,709,710,711,712,713,714,719,677,671,672,673,674,675,676,
      548,549,550,551,552,553,554,555,556,557] : Array (Fin 722))[i.val]!

private def forward (i : Fin 29) : Fin 29 :=
  (#[0,1,2,3,4,5,6,7,8,26,9,10,11,12,13,14,15,27,28,16,17,18,19,20,21,22,23,24,25]
    : Array (Fin 29))[i.val]!

private def backward (i : Fin 29) : Fin 29 :=
  (#[0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,19,20,21,22,23,24,25,26,27,28,9,17,18]
    : Array (Fin 29))[i.val]!

private def perm : Equiv.Perm (Fin 29) where
  toFun := forward
  invFun := backward
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def order : Fin 29 ≃ Fin 26 ⊕ (Fin 1 ⊕ Fin 2) :=
  perm.trans ((finSumFinEquiv (m:=26) (n:=3)).symm.trans
    (Equiv.sumCongr (.refl _) (finSumFinEquiv (m:=1) (n:=2)).symm))

def pureThird (i : Fin 26) : Fin 722 :=
  if i.val < 9 then 721 else if i.val < 16 then 677 else pure i

def third (i : Fin 29) : Fin 722 :=
  match order i with
  | .inl u => pureThird u
  | .inr (.inl _) => 721
  | .inr (.inr _) => 677

theorem third_label_order :
    ∀ i : Fin 29, (third i).val =
      if i.val < 10 then 721 else if i.val < 19 then 677 else 548 + (i.val - 19) := by
  decide +kernel

end RectangularH3.SmallWide.Split188.Seat37
