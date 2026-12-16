import A4TwinWitness

/-! Four arbitrary receiver masks. The specialized witnesses are not the
simultaneous chart point: the latter follows from intersection of opens. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem receiver (u w : Fin 2) (s : Option (Quad T) → ℂ) (hs : Function.Injective s)
    (lam : Quad T → ℂ) (hl : Function.Injective lam) :
    Blocks Prod.fst (fun i => some (u,w,i)) s lam (qParam w) := by
  intro f h₀ h₁ h₂
  have hp (i : T) := q_pair u w i f lam hl (h₀ u i) (h₁ u i)
  have hq (d : Fin 2) : ∀ j : T, f (1,d,j) = 0 := by
    refine Packing.cauchy_kernel (fun j : T => s (some (d,flip w,j)))
      (fun i : T => -s (some (u,w,i))) ?_ ?_ ?_ le_rfl (fun j => f (1,d,j)) ?_
    · intro i j h
      exact congrArg (fun p : Quad T => p.2.2) (Option.some.inj (hs h))
    · intro i j h
      exact congrArg (fun p : Quad T => p.2.2) (Option.some.inj (hs (neg_injective h)))
    · intro i j
      rw [add_comm,← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun e => flip_ne w
        (congrArg (fun p : Quad T => p.2.1) (Option.some.inj (hs e))))
    · intro i
      exact (q_transfer d u w i f s).symm.trans (h₂ d i)
  funext ⟨e,d,j⟩
  fin_cases e
  · fin_cases d
    · exact (hp j).1
    · exact (hp j).2
  · exact hq d j

omit [DecidableEq T] in
theorem receiver_open (u w : Fin 2) (s : Option (Quad T) → ℂ) (hs : Function.Injective s)
    (lam : Quad T → ℂ) (hl : Function.Injective lam) :
    Contact.Generic (Blocks Prod.fst (fun i => some (u,w,i)) s lam) := by
  classical
  exact twin_open _ _ _ _ ⟨qParam w, receiver u w s hs lam hl⟩

#print axioms receiver
#print axioms receiver_open
end
end RectangularH3.OneSided.Twin
