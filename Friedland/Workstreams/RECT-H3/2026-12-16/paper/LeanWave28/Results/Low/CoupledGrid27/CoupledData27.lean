import CoupledRows27
namespace RectangularH3.OneSided.Many.Fan.Coupled
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {t n : ℕ}

abbrev DF (t n : ℕ) := P t n → ℂ
abbrev pair (x : X t) (u : Fin 2) : P t n := .inr (sendQ (x,u))
abbrev rem (u : Fin 2) : P t n := .inr (.inl u)
abbrev common (x : Fin t) : P t n := .inr (.inr (.inr x))
def target (z : S t) : P t n := z.1.elim (rem z.2) common

open Classical in
def spill (C : Chart t n) (i : Fin n) : DF t n :=
  if h : ∃ x, head C.h x=i then pAxis (pair h.choose 0)+pAxis (pair h.choose 1) else 0

theorem spill_at (C : Chart t n) (x : X t) :
    spill C (head C.h x)=pAxis (pair x 0)+pAxis (pair x 1) := by
  unfold spill
  split
  · rename_i h
    rw [(head C.h).injective h.choose_spec]
  · rename_i h; exact (h ⟨x,rfl⟩).elim

def Y (C : Chart t n) : P t n → DF t n
  | .inl (.inl u,i) => pAxis (recv 0 i) + pAxis (recv 1 i) +
      if u=1 then spill C i else 0
  | .inl (.inr d,i) => pAxis (old (rot i d) i)
  | .inr (.inl u) => if u=0 then pAxis (rem 0)+pAxis (rem 1) else 0
  | .inr (.inr (.inl z)) => pAxis (target z)
  | .inr (.inr (.inr _)) => 0

def V : Option (P t n) → ℂ
  | none => 0
  | some (.inl (.inl _,_)) => 0
  | some (.inl (.inr _,_)) => 1
  | some (.inr (.inl _)) => 0
  | some (.inr (.inr (.inl _))) => 1
  | some (.inr (.inr (.inr _))) => 0

def par (C : Chart t n) : SharedVar (P t n) → ℂ := Sum.elim (fun x => Y C x.1 x.2) V
abbrev param (C : Chart t n) (d : Col t) := mask (g C) d (par C)

theorem plus (a b f : DF t n) : sharedDot (a+b) f = sharedDot a f+sharedDot b f := by
  simp [sharedDot,add_mul,Finset.sum_add_distrib]

theorem dz (f : DF t n) : sharedDot 0 f=0 := by simp [sharedDot]

theorem regular (C : Chart t n) (u : Fin 2) (i : Fin n) (f : DF t n) :
    sharedDot (Y C (recv u i)) f =
    f (recv 0 i)+f (recv 1 i)+(if u=1 then sharedDot (spill C i) f else 0) := by
  simp only [Y,plus,TailActual.dot_axis]
  split
  · rfl
  · rw [dz]

theorem row (C : Chart t n) (d : Col t) (p : P t n) (f : DF t n) :
    markFirst (param C d) (some p) f =
      if g C p=d then sharedDot (Y C p) f else 0 := by
  rw [markFirst,param,mask_some]
  split
  · rfl
  · exact dz f

theorem weighted (v : SharedVar (P t n) → ℂ) (lam : DF t n) (o : Option (P t n)) (f : DF t n) :
    markSecond v lam o f=markFirst v o (fun p => lam p*f p) := by
  simp only [markFirst,markSecond,sharedDot]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem minus (C : Chart t n) (d : Col t) (f : DF t n) :
    markFirst (param C d) none f =
      -(∑ p : P t n, if g C p=d then sharedDot (Y C p) f else 0) := by
  have he : markFirst (param C d) none f =
      -(∑ p : P t n, markFirst (param C d) (some p) f) := by
    unfold markFirst sharedDot
    simp only [sharedRel,Option.elim_none,Option.elim_some,neg_mul,Finset.sum_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [he]
  simp only [row]

theorem reg_eq (C : Chart t n) (u : Fin 2) (i : Fin n) (f : DF t n) :
    markFirst (param C (g C (recv u i))) (some (recv u i)) f =
      f (recv 0 i)+f (recv 1 i)+(if u=1 then sharedDot (spill C i) f else 0) := by
  rw [row,if_pos rfl,regular]

def source (d : Col t) (i : Fin n) : P t n := old ((rot i).symm d) i

theorem source_eq (C : Chart t n) (d : Col t) (i : Fin n) (f : DF t n) :
    markFirst (param C d) (some (source d i)) f=f (old d i) := by
  rw [row]
  change (if rot i ((rot i).symm d)=d then sharedDot (pAxis (old (rot i ((rot i).symm d)) i)) f else 0)=_
  rw [Equiv.apply_symm_apply,if_pos rfl,TailActual.dot_axis]

theorem old_eq (C : Chart t n) (d : Col t) (i : Fin n) (j : Col t) (f : DF t n)
    (hj : j≠(rot i).symm d) :
    markFirst (param C d) (some (old j i)) f=0 := by
  rw [row,if_neg]
  exact fun e => hj ((rot i).injective (e.trans (Equiv.apply_symm_apply (rot i) d).symm))

theorem transfer (C : Chart t n) (d : Col t) (j : Option (P t n)) (s : Option (P t n) → ℂ)
    (f : DF t n) (hj : V j=0) :
    markThird (param C d) s j f =
    (∑ i : Fin n, f (old d i)/(s (some (source d i))-s j))+
    ∑ u : S t, if live C.f u=d then f (target u)/(s (some (.inr (sendQ u)))-s j) else 0 := by
  let part (p : P t n) := V (some p)/(s (some p)-s j)*markFirst (param C d) (some p) f
  have H : markThird (param C d) s j f=∑ p : P t n, part p := by
    unfold markThird
    rw [Fintype.sum_option]
    change (V (t:=t) (n:=n) none-V j)/_*_ + (∑ i : P t n, (V (some i)-V j)/_*_) = _
    rw [hj,show V (t:=t) (n:=n) none=0 from rfl,sub_zero,zero_div,zero_mul,zero_add]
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
  have ht : ∀ u, part (rem u)=0 := by
    intro u
    change (0:ℂ)/_*_=0
    rw [zero_div,zero_mul]
  have hq : ∀ x, part (common x)=0 := by
    intro x
    change (0:ℂ)/_*_=0
    rw [zero_div,zero_mul]
  simp only [ho,ht,hq,Finset.sum_const_zero,zero_add,add_zero]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single ((rot i).symm d)]
    · change 1/(s (some (source d i))-s j)*markFirst (param C d) (some (source d i)) f=_
      rw [source_eq,div_eq_mul_inv,one_mul,mul_comm,div_eq_mul_inv]
    · intro a _ ha
      unfold part
      rw [old_eq C d i a f ha,mul_zero]
    · simp
  · apply Finset.sum_congr rfl
    intro u _
    change 1/(s (some (.inr (sendQ u)))-s j)*markFirst (param C d) (some (.inr (sendQ u))) f=_
    rw [row]
    change 1/_*(if live C.f u=d then sharedDot (pAxis (target u)) f else 0)=_
    rw [TailActual.dot_axis]
    split
    · rw [div_eq_mul_inv,one_mul,mul_comm,div_eq_mul_inv]
    · rw [mul_zero]

#print axioms transfer
end
end RectangularH3.OneSided.Many.Fan.Coupled

namespace RectangularH3.OneSided.Many.Fan.Coupled
open scoped BigOperators
noncomputable section
variable {t n : ℕ}

private theorem solve {I J S : Type*} [Fintype I] [Fintype J]
    (s : S → ℂ) (hs : Function.Injective s)
    (u : I → S) (v : J → S) (hu : Function.Injective u) (hv : Function.Injective v)
    (C : Fintype.card I ≤ Fintype.card J) (hd : ∀ i j, u i ≠ v j)
    (f : I → ℂ) (hz : ∀ j, ∑ i, f i / (s (u i) - s (v j))=0) :
    ∀ i, f i = 0 := by
  refine Packing.cauchy_kernel (s ∘ u) (fun j => -s (v j)) (hs.comp hu)
    (fun _ _ e => hv (hs (neg_injective e))) ?_ C f ?_
  · intro i j
    rw [Function.comp_apply,add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => hd i j (hs e))
  · intro j
    simpa only [Function.comp_apply,add_comm,← sub_eq_add_neg] using hz j


def Tests (C : Chart t n) (s : Option (P t n) → ℂ) (u : Fin 2) (f : DF t n) : Prop :=
  ∀ d i, markThird (param C d) s (some (recv u i)) f=0

theorem src_inj (d : Col t) :
    Function.Injective (fun i : Fin n => some (source d i)) :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2

theorem rec_inj (t : ℕ) (u : Fin 2) :
    Function.Injective (fun i : Fin n => some (recv (t:=t) u i)) :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2

theorem solve_simple (C : Chart t n) (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (u : Fin 2) (f : DF t n) (ht : Tests C s u f)
    (d : Col t) (hz : ∀ v, live C.f v=d → f (target v)=0) :
    ∀ i, f (old d i)=0 := by
  apply solve s hs (fun i => some (source d i)) (fun i => some (recv u i))
    (src_inj d) (rec_inj t u) le_rfl (fun _ _ => by simp [source])
  intro j
  have e := (transfer C d (some (recv u j)) s f rfl).symm.trans (ht d j)
  have eq (v : S t) : (if live C.f v=d then f (target v)/(s (some (.inr (sendQ v)))-s (some (recv u j))) else 0)=0 := by
    split
    · rename_i hv;rw [hz v hv,zero_div]
    · rfl
  simpa only [eq,Finset.sum_const_zero,add_zero] using e

set_option maxHeartbeats 550000 in
theorem solve_dedicated (C : Chart t n) (s : Option (P t n) → ℂ) (hs : Function.Injective s)
    (u : Fin 2) (f : DF t n) (ht : Tests C s u f)
    (x : X t) (hx : markThird (param C (live C.f (x,u))) s none f=0) : f (target (x,u))=0 := by
  let d := live C.f (x,u)
  let src : Option (Fin n) → Option (P t n) :=
    fun j => j.elim (some (.inr (sendQ (x,u)))) (fun i => some (source d i))
  let dst : Option (Fin n) → Option (P t n) :=
    fun j => j.elim none (fun i => some (recv u i))
  let w : Option (Fin n) → ℂ := fun j => j.elim (f (target (x,u))) (fun i => f (old d i))
  have hu : Function.Injective src := by
    intro i j e
    cases i <;> cases j
    · rfl
    · simp [src,source] at e
    · simp [src,source] at e
    · exact congrArg some (src_inj d e)
  have hv : Function.Injective dst := by
    intro i j e
    cases i <;> cases j
    · rfl
    · simp [dst] at e
    · simp [dst] at e
    · exact congrArg some (rec_inj t u e)
  have hd : ∀ i j, src i≠dst j := by
    intro i j
    cases i <;> cases j <;> simp [src,dst,source]
  have hr (i : Option (Fin n)) : ∑ j, w j/(s (src j)-s (dst i))=0 := by
    have hz : V (dst i)=0 := by cases i <;> rfl
    have he : markThird (param C d) s (dst i) f=0 := by
      cases i with
      | none => exact hx
      | some i => exact ht d i
    have H := (transfer C d (dst i) s f hz).symm.trans he
    rw [Fintype.sum_option]
    rw [add_comm]
    simp only [d,(live_inj C.f).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
    exact H
  exact solve s hs src dst hu hv le_rfl hd w hr none

#print axioms solve_simple
#print axioms solve_dedicated
end
end RectangularH3.OneSided.Many.Fan.Coupled
