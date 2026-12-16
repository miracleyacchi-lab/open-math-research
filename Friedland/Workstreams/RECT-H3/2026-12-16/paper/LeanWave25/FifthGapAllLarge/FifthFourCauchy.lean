import FifthFourData
namespace RectangularH3.OneSided.Many.Fifth.Four
open scoped BigOperators
noncomputable section
variable {n : ℕ}

private theorem solve {I J S : Type*} [Fintype I] [Fintype J]
    (s : S → ℂ) (hs : Function.Injective s)
    (u : I → S) (v : J → S) (hu : Function.Injective u) (hv : Function.Injective v)
    (hn : Fintype.card I ≤ Fintype.card J) (hd : ∀ i j, u i ≠ v j)
    (f : I → ℂ) (hz : ∀ j, ∑ i, f i / (s (u i) - s (v j))=0) :
    ∀ i, f i = 0 := by
  refine Packing.cauchy_kernel (s ∘ u) (fun j => -s (v j)) (hs.comp hu)
    (fun _ _ e => hv (hs (neg_injective e))) ?_ hn f ?_
  · intro i j
    rw [Function.comp_apply,add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => hd i j (hs e))
  · intro j
    simpa only [Function.comp_apply,add_comm,← sub_eq_add_neg] using hz j


def Tests (hn : 3≤n) (s : Option (P n) → ℂ) (u : Fin 2) (f : DF n) : Prop :=
  ∀ d i, markThird (param hn d) s (some (recv u i)) f=0

theorem src_inj (d : Fin 5) :
    Function.Injective (fun i : Fin n => some (source d i)) :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2

theorem rec_inj (u : Fin 2) :
    Function.Injective (fun i : Fin n => some (recv u i)) :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj (Option.some.inj e))).2

theorem solve_simple (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (u : Fin 2) (f : DF n) (ht : Tests hn s u f)
    (d : Fin 5) (hz : ∀ v, keep v=d → f (rem v)=0) :
    ∀ i, f (old d i)=0 := by
  apply solve s hs (fun i => some (source d i)) (fun i => some (recv u i))
    (src_inj d) (rec_inj u) le_rfl (fun _ _ => by simp [source])
  intro j
  have e := (transfer hn d (some (recv u j)) s f rfl).symm.trans (ht d j)
  have eq (v : Fin 2) : (if keep v=d then f (rem v)/(s (some (rem v))-s (some (recv u j))) else 0)=0 := by
    split
    · rename_i hv;rw [hz v hv,zero_div]
    · rfl
  simpa only [eq,Finset.sum_const_zero,add_zero] using e

theorem solve_z (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (u : Fin 2) (f : DF n) (ht : Tests hn s u f) :
    ∀ i, f (old 2 i)=0 :=
  solve_simple hn s hs u f ht 2 (fun v e => by
    have h := congrArg Fin.val e
    change v.val=2 at h
    omega)

theorem keep_inj : Function.Injective keep := fun _ _ e =>
  Fin.ext (congrArg (fun d : Fin 5 => d.val) e)

theorem solve_dedicated (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (u : Fin 2) (f : DF n) (ht : Tests hn s u f)
    (hx : markThird (param hn (keep u)) s none f=0) : f (rem u)=0 := by
  let d := keep u
  let src : Option (Fin n) → Option (P n) :=
    fun j => j.elim (some (rem u)) (fun i => some (source d i))
  let dst : Option (Fin n) → Option (P n) :=
    fun j => j.elim none (fun i => some (recv u i))
  let w : Option (Fin n) → ℂ := fun j => j.elim (f (rem u)) (fun i => f (old d i))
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
    · exact congrArg some (rec_inj u e)
  have hd : ∀ i j, src i≠dst j := by
    intro i j
    cases i <;> cases j <;> simp [src,dst,source]
  have hr (i : Option (Fin n)) : ∑ j, w j/(s (src j)-s (dst i))=0 := by
    have hz : V (dst i)=0 := by cases i <;> rfl
    have he : markThird (param hn d) s (dst i) f=0 := by
      cases i with
      | none => exact hx
      | some i => exact ht d i
    have H := (transfer hn d (dst i) s f hz).symm.trans he
    rw [Fintype.sum_option]
    simpa [d,keep_inj.eq_iff,src,w,add_comm] using H
  exact solve s hs src dst hu hv le_rfl hd w hr none

#print axioms solve_simple
#print axioms solve_dedicated
end
end RectangularH3.OneSided.Many.Fifth.Four
