import A4TwinRows
import A4SlotMark

/-! Extend the four balanced cores by a family of voice-zero labels.
Their Y rows may be chosen independently. They do not contaminate an
ordinary receiver test, even through the dependent spare label. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {T U : Type*} [Fintype T] [DecidableEq T] [Fintype U]

abbrev Wide (T U : Type*) := Quad T ⊕ U

def wideGroup (g : U → Fin 2) : Wide T U → Fin 2 := Sum.elim Prod.fst g

def tails (w : Fin 2) (Y : U → U → ℂ) : SharedVar (Wide T U) → ℂ :=
  Sum.elim
    (fun jp => jp.1.elim (fun j => jp.2.elim (qY w j) (fun _ => 0))
      (fun j => jp.2.elim (fun _ => 0) (Y j)))
    (fun i => i.elim 0 (fun j => j.elim (fun a => qV w (some a)) (fun _ => 0)))

def keep : Option (Quad T) → Option (Wide T U) := Option.map Sum.inl

omit [Fintype T] [Fintype U] [DecidableEq T] in
theorem keep_inj : Function.Injective (keep (T:=T) (U:=U)) := by
  intro i j h;cases i <;> cases j <;> simp [keep] at *; assumption

theorem core_first (d w : Fin 2) (g : U → Fin 2) (Y : U → U → ℂ) (i : Quad T)
    (f : Wide T U → ℂ) :
    markFirst (mask (wideGroup g) d (tails w Y)) (some (.inl i)) f =
    markFirst (mask Prod.fst d (qParam w)) (some i) (f ∘ Sum.inl) := by
  unfold markFirst
  rw [mask_some,mask_some]
  by_cases h : i.1=d <;>
    simp [wideGroup,h,sharedDot,sharedY,tails,qParam,Fintype.sum_sum_type]

theorem core_second (d w : Fin 2) (g : U → Fin 2) (Y : U → U → ℂ) (i : Quad T)
    (f lam : Wide T U → ℂ) :
    markSecond (mask (wideGroup g) d (tails w Y)) lam (some (.inl i)) f =
    markSecond (mask Prod.fst d (qParam w)) (lam ∘ Sum.inl) (some i) (f ∘ Sum.inl) := by
  unfold markSecond
  rw [mask_some,mask_some]
  by_cases h : i.1=d <;>
    simp [wideGroup,h,sharedDot,sharedY,tails,qParam,Fintype.sum_sum_type]

theorem core_third (d u w : Fin 2) (g : U → Fin 2) (Y : U → U → ℂ) (i : T)
    (f : Wide T U → ℂ) (s : Option (Wide T U) → ℂ) :
    markThird (mask (wideGroup g) d (tails w Y)) s (some (.inl (u,w,i))) f =
    markThird (mask Prod.fst d (qParam w)) (s ∘ keep) (some (u,w,i)) (f ∘ Sum.inl) := by
  have hv : qV w (some (u,w,i))=0 := if_neg (Ne.symm (flip_ne w))
  let v := mask (wideGroup g) d (tails (T:=T) w Y)
  let z := mask Prod.fst d (qParam (T:=T) w)
  have v0 : sharedV v none = 0 := rfl
  have z0 : sharedV z none = 0 := rfl
  have vx (p : Quad T) : sharedV v (some (.inl p)) = qV w (some p) := rfl
  have vy (j : U) : sharedV v (some (.inr j)) = 0 := rfl
  have zx (p : Quad T) : sharedV z (some p) = qV w (some p) := rfl
  change markThird v s (some (.inl (u,w,i))) f =
    markThird z (s ∘ keep) (some (u,w,i)) (f ∘ Sum.inl)
  unfold markThird
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [v0,z0,vx,vy,zx,hv,sub_zero,zero_div,zero_mul,Finset.sum_const_zero,
    add_zero,zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact congrArg (fun x => qV w (some j) / (s (some (.inl j)) - s (some (.inl (u,w,i)))) * x)
    (core_first d w g Y j f)

#print axioms core_third
end
end RectangularH3.OneSided.Twin
