import FifthFourPure
namespace RectangularH3.OneSided.Many.Fifth.Four
open TailPlus (Wide Tail)
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

abbrev DF (n : ℕ) := P n → ℂ
abbrev pair (u : Fin 2) : P n := .inr (.inl u)
abbrev rem (u : Fin 2) : P n := .inr (.inr (.inl u))
abbrev old (d : Fin 5) (i : Fin n) : P n := .inl (.inr d,i)
abbrev keep (u : Fin 2) : Fin 5 := ⟨u.val,by omega⟩

def Y (hn : 3≤n) : P n → DF n
  | .inl (.inl u,i) => pAxis (recv 0 i) + pAxis (recv 1 i) +
      if u=1 ∧ i=atTwo hn then pAxis (rem 0)+pAxis (rem 1) else 0
  | .inl (.inr d,i) => pAxis (old (rot i d) i)
  | .inr (.inl _) => pAxis (pair 0)+pAxis (pair 1)
  | .inr (.inr (.inl u)) => pAxis (rem u)
  | .inr (.inr (.inr e)) => Fin.elim0 e

def V : Option (P n) → ℂ
  | none => 0
  | some (.inl (.inl _,_)) => 0
  | some (.inl (.inr _,_)) => 1
  | some (.inr (.inl _)) => 0
  | some (.inr (.inr _)) => 1

def par (hn : 3≤n) : SharedVar (P n) → ℂ := Sum.elim (fun x => Y hn x.1 x.2) V
abbrev param (hn : 3≤n) (d : Fin 5) := mask (g hn) d (par hn)

theorem plus (a b f : DF n) : sharedDot (a+b) f = sharedDot a f+sharedDot b f := by
  simp [sharedDot,add_mul,Finset.sum_add_distrib]

theorem dz (f : DF n) : sharedDot 0 f=0 := by simp [sharedDot]

theorem regular (hn : 3≤n) (u : Fin 2) (i : Fin n) (f : DF n) :
    sharedDot (Y hn (recv u i)) f =
    f (recv 0 i)+f (recv 1 i)+(if u=1 ∧ i=atTwo hn then f (rem 0)+f (rem 1) else 0) := by
  simp only [Y,plus,TailActual.dot_axis]
  split <;> simp only [plus,TailActual.dot_axis,dz]

theorem row (hn : 3≤n) (d : Fin 5) (p : P n) (f : DF n) :
    markFirst (param hn d) (some p) f =
      if g hn p=d then sharedDot (Y hn p) f else 0 := by
  rw [markFirst,param,mask_some]
  split
  · rfl
  · exact dz f

theorem weighted (v : SharedVar (P n) → ℂ) (lam : DF n) (o : Option (P n)) (f : DF n) :
    markSecond v lam o f=markFirst v o (fun p => lam p*f p) := by
  simp only [markFirst,markSecond,sharedDot]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem minus (hn : 3≤n) (d : Fin 5) (f : DF n) :
    markFirst (param hn d) none f =
      -(∑ p : P n, if g hn p=d then sharedDot (Y hn p) f else 0) := by
  have he : markFirst (param hn d) none f =
      -(∑ p : P n, markFirst (param hn d) (some p) f) := by
    unfold markFirst sharedDot
    simp only [sharedRel,Option.elim_none,Option.elim_some,neg_mul,Finset.sum_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [he]
  simp only [row]

theorem reg_eq (hn : 3≤n) (u : Fin 2) (i : Fin n) (f : DF n) :
    markFirst (param hn (g hn (recv u i))) (some (recv u i)) f =
      f (recv 0 i)+f (recv 1 i)+(if u=1 ∧ i=atTwo hn then f (rem 0)+f (rem 1) else 0) := by
  rw [row,if_pos rfl,regular]

def source (d : Fin 5) (i : Fin n) : P n := old ((rot i).symm d) i

theorem source_eq (hn : 3≤n) (d : Fin 5) (i : Fin n) (f : DF n) :
    markFirst (param hn d) (some (source d i)) f=f (old d i) := by
  rw [row]
  change (if rot i ((rot i).symm d)=d then sharedDot (pAxis (old (rot i ((rot i).symm d)) i)) f else 0)=_
  rw [Equiv.apply_symm_apply,if_pos rfl,TailActual.dot_axis]

theorem old_eq (hn : 3≤n) (d : Fin 5) (i : Fin n) (j : Fin 5) (f : DF n)
    (hj : j≠(rot i).symm d) :
    markFirst (param hn d) (some (old j i)) f=0 := by
  rw [row,if_neg]
  exact fun e => hj ((rot i).injective (e.trans (Equiv.apply_symm_apply (rot i) d).symm))

theorem transfer (hn : 3≤n) (d : Fin 5) (j : Option (P n)) (s : Option (P n) → ℂ)
    (f : DF n) (hj : V j=0) :
    markThird (param hn d) s j f =
    (∑ i : Fin n, f (old d i)/(s (some (source d i))-s j))+
    ∑ u : Fin 2, if keep u=d then f (rem u)/(s (some (rem u))-s j) else 0 := by
  let part (p : P n) := V (some p)/(s (some p)-s j)*markFirst (param hn d) (some p) f
  have H : markThird (param hn d) s j f=∑ p : P n, part p := by
    unfold markThird
    rw [Fintype.sum_option]
    change (V (n:=n) none-V j)/_*_ + (∑ i : P n, (V (some i)-V j)/_*_) = _
    rw [hj,show V (n:=n) none=0 from rfl,sub_zero,zero_div,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro p _
    rw [sub_zero]
    rfl
  rw [H,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  have ho : ∀ u i, part (recv u i)=0 := by
    intro u i
    change (0:ℂ)/_*_=0
    rw [zero_div,zero_mul]
  have ht : ∀ u, part (pair u)=0 := by
    intro u
    change (0:ℂ)/_*_=0
    rw [zero_div,zero_mul]
  simp only [ho,ht,Finset.sum_const_zero,zero_add,Fintype.sum_empty,add_zero]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single ((rot i).symm d)]
    · change 1/(s (some (source d i))-s j)*markFirst (param hn d) (some (source d i)) f=_
      rw [source_eq,div_eq_mul_inv,one_mul,mul_comm,div_eq_mul_inv]
    · intro a _ ha
      unfold part
      rw [old_eq hn d i a f ha,mul_zero]
    · simp
  · apply Finset.sum_congr rfl
    intro u _
    change 1/(s (some (rem u))-s j)*markFirst (param hn d) (some (rem u)) f=_
    rw [row]
    change 1/_*(if keep u=d then sharedDot (pAxis (rem u)) f else 0)=_
    rw [TailActual.dot_axis]
    split
    · rw [div_eq_mul_inv,one_mul,mul_comm,div_eq_mul_inv]
    · rw [mul_zero]

#print axioms transfer
end
end RectangularH3.OneSided.Many.Fifth.Four
