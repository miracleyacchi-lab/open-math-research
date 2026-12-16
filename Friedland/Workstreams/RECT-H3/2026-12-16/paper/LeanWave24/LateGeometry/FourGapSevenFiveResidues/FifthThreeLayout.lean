import ManyReserve

namespace RectangularH3.OneSided.Many.TailFlex.FifthThree
open Fin.NatCast
noncomputable section
variable {n : ℕ}

def spareIdx (n : ℕ) : ℕ := if n%5=4 then n+1 else n

theorem spare_bounds (hn : 2≤n) : n≤spareIdx n ∧ spareIdx n<2*n := by
  unfold spareIdx
  split <;> omega

theorem spare_colour_bound (n : ℕ) : spareIdx n%5<4 := by
  unfold spareIdx
  split <;> omega

def extraColour (n : ℕ) : Fin 4 := ⟨spareIdx n%5, spare_colour_bound n⟩

def reserve3 (hn : 2≤n) : Lot 5 n :=
  let p := (Offset.pairPack n).symm ⟨spareIdx n,(spare_bounds hn).2⟩
  (.inl p.1,p.2)

theorem reserve3_colour (hn : 2≤n) : group (reserve3 hn)=(extraColour n).castSucc := by
  change ((↑(Offset.pairPack n ((Offset.pairPack n).symm
    ⟨spareIdx n,(spare_bounds hn).2⟩)) : ℕ) : Fin 5) = (extraColour n).castSucc
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [Fin.val_natCast]
  rfl

theorem carry_zero (h : 5≤2*n) (i : Fin n) : (carry h (0:Fin 5) i).val=i.val := by
  have he : (rot i (0:Fin 5)).val=i.val%5 := by
    change ((i.val : Fin 5)+0).val=i.val%5
    rw [add_zero,Fin.val_natCast]
  change 5*(i.val/5)+(rot i (0:Fin 5)).val=i.val
  rw [he]
  omega

theorem reserve3_no_donor (hn : 2≤n) (h : 5≤2*n) (r : Fin 5 × Fin n) :
    reserve3 hn ≠ donor h (.inr 0) r := by
  intro he
  unfold donor at he
  dsimp only at he
  split at he
  · rename_i h0
    have h0' := Sum.inr.inj h0
    rw [←h0'] at he
    have hh :
        (⟨spareIdx n,(spare_bounds hn).2⟩ : Fin (2*n))=carry h (0:Fin 5) r.2 := by
      apply (Offset.pairPack n).symm.injective
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
        (congrArg (fun p : Lot 5 n => p.2) he)
    have hv := congrArg Fin.val hh
    change spareIdx n=(carry h (0:Fin 5) r.2).val at hv
    rw [carry_zero] at hv
    have := (spare_bounds hn).1
    have := r.2.isLt
    omega
  · simp [reserve3] at he

theorem reserve3_no_owner (hn : 2≤n) (h : 5≤2*n) : reserve3 hn ≠ Offset.reserve h 0 := by
  intro e
  have he := congrArg group e
  rw [reserve3_colour,Offset.reserve_group] at he
  have h4 : Offset.prev 5 (0:Fin 5) = 4 := by decide +kernel
  rw [h4] at he
  have hv := congrArg Fin.val he
  have hd := (extraColour n).isLt
  change (extraColour n).val=4 at hv
  omega

end
end RectangularH3.OneSided.Many.TailFlex.FifthThree
