import A4TrimIndex

/-! Extend an alleged kernel vector by zero at the missing corner.
First and weighted rows on retained labels then agree literally. -/
namespace RectangularH3.OneSided.Twin.Trim
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def group3 : Three T → Fin 2 := fun p => (inc p).1

def restrictQ (w : Fin 2) : SharedVar (Three T) → ℂ :=
  Sum.elim (fun jp => qY w (inc jp.1) (inc jp.2)) (fun j => qV w (embed j))

theorem masked (d w : Fin 2) (i p : Three T) :
    sharedRel (mask group3 d (restrictQ w)) (some i) p =
    sharedRel (mask Prod.fst d (qParam w)) (some (inc i)) (inc p) := by
  rw [mask_some,mask_some]
  by_cases h : (inc i).1=d <;> simp [group3,h,sharedY,restrictQ,qParam]

theorem first (d w : Fin 2) (i : Three T) (f : Three T → ℂ) :
    markFirst (mask group3 d (restrictQ w)) (some i) f =
    markFirst (mask Prod.fst d (qParam w)) (some (inc i)) (extend f) := by
  unfold markFirst sharedDot
  rw [total]
  simp only [ext_corner,mul_zero,zero_add,ext_inc,masked]

theorem second (d w : Fin 2) (i : Three T) (f : Three T → ℂ) (lam : Full T → ℂ) :
    markSecond (mask group3 d (restrictQ w)) (lam ∘ inc) (some i) f =
    markSecond (mask Prod.fst d (qParam w)) lam (some (inc i)) (extend f) := by
  unfold markSecond sharedDot
  rw [total]
  simp only [ext_corner,mul_zero,zero_add,ext_inc,masked,Function.comp_apply]

theorem corner_zero (d w : Fin 2) (f : Three T → ℂ) :
    qV w (some (corner (T:=T))) *
      markFirst (mask Prod.fst d (qParam w)) (some corner) (extend f) = 0 := by
  by_cases h : (1 : Fin 2)=flip w
  · have hc : qY w (corner (T:=T)) = pAxis corner := if_pos h
    unfold markFirst
    rw [mask_some]
    split
    · change qV w _ * sharedDot (qY w corner) (extend f)=0
      rw [hc]
      simp [sharedDot,pAxis,ite_mul]
    · simp [sharedDot]
  · have hv : qV w (some (corner (T:=T)))=0 := if_neg h
    rw [hv,zero_mul]

#print axioms first
#print axioms second
#print axioms corner_zero
end
end RectangularH3.OneSided.Twin.Trim
