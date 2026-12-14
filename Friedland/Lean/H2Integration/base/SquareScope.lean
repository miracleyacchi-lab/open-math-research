import Fixed87
import SquareCheck
namespace SquareOfficial
open ResearchVerification.Friedland ResearchVerification.Friedland.SquareH2
  ResearchVerification.Friedland.SquareWidthAnchors

theorem exact_iff : H2 ↔ Fixed87.Left := by
  rw [exact_statement]
  exact Fixed87.iff_left

theorem exact_of_checks (h : Fixed87.all=true) : H2 := Fixed87.exact_of_all h

def lower (a : ℕ) : ℕ :=
  match a with
  | 8 => 33
  | 9 => 18
  | 10 | 11 | 12 => 17
  | 13 | 14 => 15
  | 16 => 20
  | 17 => 18
  | 18 => 21
  | 19 => 23
  | 21 => 23
  | 22 => 25
  | _ => a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds : ∀ j,lower (Fixed87.pair j).1 ≤ (Fixed87.pair j).2 := by decide +kernel

theorem initial (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m) (hs : m < lower a) : BoundedSquare a m := by
  apply Fixed87.for_width a m ha hm
  intro j h
  have he : (Fixed87.pair j).1=a := h.1
  have hl : (Fixed87.pair j).2 ≤ m := h.2.1
  have hh := bounds j
  rw [he] at hh
  omega

def exception (j : Fin 37) := ClosedAxes.gap ⟨j.val+1,by omega⟩
theorem above13 (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m)
    (h : ∀ j, exception j≠(a,m)) : BoundedSquare a m := by
  by_cases e : (a,m)=(14,14)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Fixed88.rank2744
  apply ClosedAxes.except_list a ha m hm
  rintro ⟨i,hi⟩
  by_cases he : i.val=0
  · have hz : i=0 := Fin.ext he
    subst i
    exact e (hi.symm.trans (by decide))
  let j : Fin 37 := ⟨i.val-1,by omega⟩
  apply h j
  unfold exception
  rw [show (⟨j.val+1,by omega⟩ : Fin 38)=i by apply Fin.ext;unfold j;simp;omega]
  exact hi

def Used (a m : ℕ) (j : Fin 87) : Prop :=
  Trim.Uses a m (Fixed89.pick (Fixed88.pick (Fixed87.pick j)))

theorem from_used (a m : ℕ) (ha : 8 ≤ a) (hm : a ≤ m)
    (hc : ∀ j,Used a m j → Fixed89.check (Fixed88.pick (Fixed87.pick j))=true) :
    BoundedSquare a m := by
  apply Fixed87.for_width a m ha hm
  intro j hj
  have he : (Fixed87.pair j).1=a := hj.1
  rw [← he]
  exact Fixed89.result _ (hc j hj)
end SquareOfficial
