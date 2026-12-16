import FanAddress26
import TopExceptionalLayout

namespace RectangularH3.OneSided.Many.Fan.Odd
noncomputable section
open TailActual.TopExceptional (M last ordinaryAt)
open _root_.RectangularH3.OneSided.Many.Fan.Uniform (B T Q W)
set_option linter.unusedSectionVars false
variable {n : ℕ}

abbrev P (n : ℕ) := W (M n) n n 1
abbrev D (n : ℕ) := Q n 1

theorem pen (hn : 0<n) : Uniform.Plan (M n) 2 n 1 := by
  unfold M; constructor <;> omega

def code (hn : 0<n) : D n ≃ Fin (M n) := Uniform.addr (pen hn)
def tint (hn : 0<n) : P n → Fin (M n) := Sum.elim group (code hn)

def spare (hn : 0<n) := (code hn).symm (last n)
def box (hn : 0<n) : D n ≃ D n := Equiv.swap (.inl 0) (spare hn)

def num (hn : 0<n) : T n 1 ≃ Fin (2*n-1) :=
  Fintype.equivFinOfCardEq (by
    simp only [T,B,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
    omega)

def other (hn : 0<n) (t : T n 1) : Fin (M n) :=
  if (num hn t).val=0 then 0 else
  ⟨(num hn t).val+2, by have := (num hn t).isLt;unfold M;omega⟩

def ord (hn : 0<n) (q : D n) : Bucket (M n) :=
  Sum.elim Sum.inl (fun t => .inr (other hn t)) ((box hn).symm q)

def idx (hn : 0<n) (j : Fin 2) : Fin (M n) := ⟨j.val+1, by unfold M;omega⟩
def dep (hn : 0<n) (d : Fin (M n)) : Bucket (M n) :=
  .inr (idx hn ⟨d.val%2,by omega⟩)
def tag (hn : 0<n) : Labels (P n) (M n) → Bucket (M n) :=
  Sum.elim (Sum.elim Prod.fst (ord hn)) (dep hn)

theorem box_spare (hn : 0<n) : box hn (.inl 0)=spare hn := Equiv.swap_apply_left _ _
theorem ord_spare (hn : 0<n) : ord hn (spare hn)=.inl 0 := by
  unfold ord
  rw [←box_spare,Equiv.symm_apply_apply]
  rfl

theorem ord_cover (hn : 0<n) (k : Bucket (M n)) :
    (∃ q, ord hn q=k) ∨ ∃ j : Fin 2, k=.inr (idx hn j) := by
  cases k with
  | inl i =>
    left;refine ⟨box hn (.inl i),?_⟩
    unfold ord; rw [Equiv.symm_apply_apply];rfl
  | inr k =>
    have hk := k.isLt
    unfold M at hk
    by_cases h : k.val=1 ∨ k.val=2
    · right
      rcases h with e|e
      · exact ⟨0,congrArg Sum.inr (Fin.ext e)⟩
      · exact ⟨1,congrArg Sum.inr (Fin.ext e)⟩
    left
    let d : Fin (2*n-1) := ⟨k.val-2,by omega⟩
    refine ⟨box hn (.inr ((num hn).symm d)),?_⟩
    unfold ord;rw [Equiv.symm_apply_apply]
    apply congrArg Sum.inr
    unfold other
    split
    · rename_i he
      rw [Equiv.apply_symm_apply] at he
      change k.val-2=0 at he
      exact Fin.ext (show 0=k.val by omega)
    · rename_i he
      rw [Equiv.apply_symm_apply] at he
      change k.val-2≠0 at he
      apply Fin.ext
      dsimp only
      rw [Equiv.apply_symm_apply]
      change k.val-2+2=k.val
      omega

def perm (hn : 0<n) (q : D n) : D n ≃ D n :=
  (Equiv.swap (.inl 1) ((box hn).symm q)).trans (box hn)

def send (hn : 0<n) (q : D n) : T n 1 ↪ D n :=
  ⟨fun t => perm hn q (.inr t),fun _ _ h => Sum.inr.inj ((perm hn q).injective h)⟩

theorem send_ne (hn : 0<n) (q : D n) (t : T n 1) : send hn q t ≠ q := by
  have he : perm hn q (.inl 1) = q := by
    simp only [perm,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]
  exact fun e => by
    have := (perm hn q).injective (show perm hn q (.inr t)=perm hn q (.inl 1) from e.trans he.symm)
    simp at this

theorem send_safe (hn : 0<n) (q : D n) (t : T n 1) : send hn q t ≠ spare hn := by
  intro e
  have he : Equiv.swap (.inl (1:Fin 2)) ((box hn).symm q) (.inr t) = .inl 0 :=
    (box hn).injective (e.trans (box_spare hn).symm)
  rw [Equiv.swap_apply_def] at he
  split at he
  · simp_all
  · split at he <;> simp at he

#print axioms ord_cover
#print axioms send_safe
end
end RectangularH3.OneSided.Many.Fan.Odd

namespace RectangularH3.OneSided.Many.Fan.Odd
noncomputable section
open TailActual.TopExceptional (M last ordinaryAt ordinary_colour equal_replacement_column)
open _root_.RectangularH3.OneSided.Many.Fan.Uniform (B T Q W)
set_option linter.unusedSectionVars false
variable {n : ℕ}

/-- When m=2n+1, the old ordinary part lacks the last colour. Use
one tail row for that colour and preserve every other tail label. -/
def row (hn : 0<n) (k : Bucket (M n)) (r : Fin (M n) × Fin n) : P n :=
  let v := (rot r.2).symm r.1
  if k=.inr v then
    if h : r.1.val<2*n then .inl (ordinaryAt ⟨r.1.val,h⟩) else .inr (spare hn)
  else .inl (.inr v,r.2)

theorem row_color (hn : 0<n) (k : Bucket (M n)) (r : Fin (M n) × Fin n) :
    tint hn (row hn k r) = r.1 := by
  unfold row
  dsimp only
  split
  · split
    · exact ordinary_colour _
    · rename_i h
      change code hn ((code hn).symm (last n))=r.1
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      have := r.1.isLt
      change 2*n=r.1.val
      unfold M at this
      omega
  · exact Equiv.apply_symm_apply (rot r.2) r.1

theorem row_no_recv (hn : 0<n) (k : Bucket (M n)) (r : Fin (M n) × Fin n)
    (i : Fin n) : row hn k r ≠ .inl (k,i) := by
  unfold row
  dsimp only
  split
  · rename_i he
    split
    · rw [he]
      simp [ordinaryAt]
    · simp
  · rename_i he
    intro e
    exact he (congrArg (fun p : Lot (M n) n => p.1) (Sum.inl.inj e)).symm

theorem row_inj (hn : 0<n) (k : Bucket (M n)) : Function.Injective (row hn k) := by
  rintro ⟨d,i⟩ ⟨e,v⟩ he
  have hd := congrArg (tint hn) he
  rw [row_color,row_color] at hd
  change d=e at hd
  subst e
  refine Prod.ext rfl ?_
  change i=v
  unfold row at he
  dsimp only at he
  by_cases hi : k=.inr ((rot i).symm d)
  · by_cases hv : k=.inr ((rot v).symm d)
    · exact equal_replacement_column k d i v hi hv
    · rw [if_pos hi,if_neg hv] at he
      split at he
      · simp [ordinaryAt] at he
      · simp at he
  · by_cases hv : k=.inr ((rot v).symm d)
    · rw [if_neg hi,if_pos hv] at he
      split at he
      · simp [ordinaryAt] at he
      · simp at he
    · rw [if_neg hi,if_neg hv] at he
      exact congrArg (fun p : Lot (M n) n => p.2) (Sum.inl.inj he)

theorem row_tail (hn : 0<n) (k : Bucket (M n)) (q : D n) (r : Fin (M n) × Fin n)
    (he : row hn k r=.inr q) : spare hn=q := by
  unfold row at he
  dsimp only at he
  split at he
  · split at he
    · simp at he
    · exact Sum.inr.inj he
  · simp at he

theorem row_ord_safe (hn : 0<n) (q : D n) (r : Fin (M n) × Fin n) :
    row hn (ord hn q) r ≠ .inr q := by
  intro e
  have he := row_tail hn _ q r e
  subst q
  rw [ord_spare] at e
  simp [row] at e

def asFin (hn : 0<n) (j : Fin 2) : Fin (M n) := ⟨j.val,by unfold M;omega⟩
def first (hn : 0<n) (j : Fin 2) : Lot (M n) n := ordinaryAt ⟨j.val, by omega⟩

theorem first_color (hn : 0<n) (j : Fin 2) : group (first hn j)=asFin hn j := ordinary_colour _

open Fin.NatCast in
theorem avoid (hn : 0<n) (j : Fin 2) (i : Fin n) :
    rot i (idx hn j) ≠ asFin hn j := by
  intro he
  have hv := congrArg Fin.val he
  change ((i.val : Fin (M n))+(idx hn j)).val=j.val at hv
  rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show i.val<M n by unfold M;omega)] at hv
  change (i.val+(j.val+1)) % (M n)=j.val at hv
  rw [Nat.mod_eq_of_lt (show i.val+(j.val+1)<M n by unfold M;omega)] at hv
  omega

theorem first_safe (hn : 0<n) (j : Fin 2) (r : Fin (M n) × Fin n) :
    row hn (.inr (idx hn j)) r ≠ .inl (first hn j) := by
  intro e
  have hc := congrArg (tint hn) e
  rw [row_color] at hc
  change r.1=group (first hn j) at hc
  rw [first_color] at hc
  unfold row at e
  dsimp only at e
  split at e
  · rename_i he
    exact avoid hn j r.2 (by rw [Sum.inr.inj he,Equiv.apply_symm_apply,hc])
  · simp [first,ordinaryAt] at e

#print axioms row_inj
#print axioms first_safe
end
end RectangularH3.OneSided.Many.Fan.Odd
