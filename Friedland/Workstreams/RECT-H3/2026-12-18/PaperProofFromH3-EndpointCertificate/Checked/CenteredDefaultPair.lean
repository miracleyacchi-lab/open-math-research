import CenteredAcceptedPlan

namespace RectangularH3.Centered.Bank.PairBook
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} (B : Bank C g c)

def initial (i j : Fin B.depth) (h : i ≠ j)
    (hp : C.roster.n (B.idx i.succ) ≤ B.e)
    (hs : C.roster.n (B.idx j.succ) ≤ B.e) : PairBook B :=
  ⟨i,j,h,Fin.castLEEmb hp,Fin.castLEEmb hs⟩

/-- For the standard cyclic path the primary and secondary donors occupy
the first and second exterior entries; both start in label order. -/
def firstTwo (hdepth : 2 ≤ B.depth)
    (hp : C.roster.n (B.idx (⟨0, by omega⟩ : Fin B.depth).succ) ≤ B.e)
    (hs : C.roster.n (B.idx (⟨1, by omega⟩ : Fin B.depth).succ) ≤ B.e) : PairBook B :=
  initial B ⟨0,by omega⟩ ⟨1,by omega⟩ (by
    intro h
    have hh := congrArg Fin.val h
    change (0 : ℕ) = 1 at hh
    omega) hp hs

end
end RectangularH3.Centered.Bank.PairBook
