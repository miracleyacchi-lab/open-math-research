import TwinTailClear
import TailActualGrid
import OneTailPlan
import FifthNineteen

namespace RectangularH3.OneSided.Many.Fifth.Four
open TailPlus (Wide Tail)
open Fin.NatCast
noncomputable section

abbrev T := Fin 2 ⊕ Fin 0
abbrev Q := Tail T
abbrev P (n : ℕ) := Wide 5 n T
abbrev K := Bucket 5
abbrev R (n : ℕ) := Fin 5 × Fin n
variable {n : ℕ}

def tint : Q → Fin 5
  | .inl u => ⟨u.val, by omega⟩
  | .inr (.inl u) => ⟨u.val, by omega⟩
  | .inr (.inr e) => Fin.elim0 e

def order : Q → K
  | .inl u => .inr ⟨u.val+1,by omega⟩
  | .inr (.inl u) => .inr ⟨u.val+3,by omega⟩
  | .inr (.inr e) => Fin.elim0 e

def dep (d : Fin 5) : K :=
  if d.val<2 then .inl ⟨d.val%2,by omega⟩ else if d=2 then .inl 0 else .inr 0

def tag : Labels (P n) 5 → K := Sum.elim (Sum.elim Prod.fst order) dep

def atTwo (hn : 3≤n) : Fin n := ⟨2,hn⟩
def swap (hn : 3≤n) : Fin n ≃ Fin n := Equiv.swap (atTwo hn) ⟨0,by omega⟩

def g (hn : 3≤n) : P n → Fin 5
  | .inl (.inl u,i) => if u=0 then (i.val : Fin 5)
      else (((swap hn i).val+2 : ℕ) : Fin 5)
  | .inl (.inr j,i) => rot i j
  | .inr q => tint q

abbrev recv (u : Fin 2) (i : Fin n) : P n := .inl (.inl u,i)

theorem shared_g (hn : 3≤n) (u : Fin 2) : g hn (recv u (atTwo hn))=2 := by
  fin_cases u
  · rfl
  · simp [g,swap]

def patch (hn : 3≤n) (d : Fin 5) (i : Fin n) : P n :=
  if h : 5*(i.val/5)+d.val<n then .inl (.inl 0,⟨_,h⟩)
  else .inl (.inl 1,swap hn ⟨(d.val+3)%5,by omega⟩)

theorem patch_color (hn : 3≤n) (d : Fin 5) (i : Fin n) : g hn (patch hn d i)=d := by
  unfold patch
  split
  · change ((5*(i.val/5)+d.val : ℕ) : Fin 5)=d
    apply Fin.ext
    rw [Fin.val_natCast]
    omega
  · simp only [g,if_neg (by decide : (1:Fin 2) ≠ 0),swap,Equiv.swap_apply_self]
    apply Fin.ext
    rw [Fin.val_natCast]
    omega

theorem patch_no_dep (hn : 3≤n) (d : Fin 5) (i : Fin n) (j : Fin 5) (l : Fin n) :
    patch hn d i ≠ .inl (.inr j,l) := by unfold patch;split <;> simp

theorem patch_quotient (hn : 3≤n) (d : Fin 5) (i j : Fin n)
    (e : patch hn d i=patch hn d j) : i.val/5=j.val/5 := by
  unfold patch at e
  split at e <;> split at e
  · have h := congrArg (fun p : Lot 5 n => p.2.val) (Sum.inl.inj e)
    change 5*(i.val/5)+d.val=5*(j.val/5)+d.val at h
    omega
  · simp at e
  · simp at e
  · omega

def core (hn : 3≤n) (k : Fin 5) (r : R n) : P n :=
  let j := (rot r.2).symm r.1
  if k=j then patch hn r.1 r.2 else .inl (.inr j,r.2)

theorem core_color (hn : 3≤n) (k : Fin 5) (r : R n) :
    g hn (core hn k r)=r.1 := by
  unfold core
  dsimp only
  split
  · exact patch_color hn _ _
  · exact Equiv.apply_symm_apply (rot r.2) r.1

theorem core_ne (hn : 3≤n) (k : Fin 5) (r : R n) (i : Fin n) :
    core hn k r≠.inl (.inr k,i) := by
  unfold core
  dsimp only
  split
  · exact patch_no_dep hn _ _ _ _
  · rename_i h; simp [Ne.symm h]

theorem core_no_tail (hn : 3≤n) (k : Fin 5) (r : R n) (q : Q) :
    core hn k r≠.inr q := by
  unfold core
  dsimp only
  split
  · unfold patch; split <;> simp
  · simp

theorem core_inj (hn : 3≤n) (k : Fin 5) : Function.Injective (core hn k) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ he
  have h := congrArg (g hn) he
  rw [core_color,core_color] at h
  change d=e at h
  subst e
  refine Prod.ext rfl ?_
  change i=j
  unfold core at he
  dsimp only at he
  split at he <;> split at he
  · rename_i hi hj
    have hq := patch_quotient hn d i j he
    have hr : rot i k = rot j k := by
      calc
        _ = d := by rw [hi,Equiv.apply_symm_apply]
        _ = _ := by rw [hj,Equiv.apply_symm_apply]
    have he' : (i.val : Fin 5)=(j.val : Fin 5) := add_right_cancel
      (show (i.val : Fin 5)+k=(j.val : Fin 5)+k from hr)
    have hm := congrArg Fin.val he'
    change i.val%5=j.val%5 at hm
    exact Fin.ext (by omega)
  · exact (patch_no_dep hn _ _ _ _ he).elim
  · exact (patch_no_dep hn _ _ _ _ he.symm).elim
  · exact congrArg (fun p : Lot 5 n => p.2) (Sum.inl.inj he)

theorem core_zero_ne (hn : 3≤n) (r : R n) (i : Fin n) :
    core hn 0 r ≠ recv 1 i := by
  unfold core
  dsimp only
  split
  · rename_i he
    have h : rot r.2 (0:Fin 5)=r.1 := by rw [he,Equiv.apply_symm_apply]
    have hd : r.1.val=r.2.val%5 := by
      change (r.2.val : Fin 5)+0=r.1 at h
      rw [add_zero] at h
      rw [←h,Fin.val_natCast]
    unfold patch
    rw [dif_pos (by omega)]
    simp [recv]
  · simp [recv]

#print axioms core_inj
#print axioms core_zero_ne
end
end RectangularH3.OneSided.Many.Fifth.Four
