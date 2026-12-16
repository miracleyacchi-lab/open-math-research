import OrbitAnchorRev32

/-! The same reflection with zero anchors, so no special-purpose inverse
formula or fixed-label hypothesis is needed on a free orbit system. -/
namespace RectangularH3.OrbitFixed28.Anchor.Rev32

variable {a b c s n : ℕ}
variable {A : Fin a → Fin n} {B : Fin b → Fin n} {C : Fin c → Fin n}
variable {p q r h k : Fin n}
variable {F : Type*} [CommSemiring F]

theorem fixed_zero (x : Fin s → Fin a → F) :
    fixed (Fin.elim0 : Fin 0 → Fin a) x = x := by
  funext t i
  have e : (finSumFinEquiv.symm t : Fin s ⊕ Fin 0) = Sum.inl t :=
    finSumFinEquiv_symm_apply_castAdd (n:=0) t
  unfold fixed
  rw [e]
  rfl

theorem free_iff (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (s : ℕ) (h : Fin n) :
    Good A B C Fin.elim0 Fin.elim0 Fin.elim0 s h F ↔ HasBlock A B C s h F := by
  simp only [Good,HasBlock,matrix,fixed_zero]

variable [NeZero n]

theorem reverseFree (hA : ∀ i, A i.rev + A i = p)
    (hB : ∀ j, B j.rev + B j = q) (hC : ∀ l, C l.rev + C l = r)
    (hk : k+h = p+(q+r))
    (ok : HasBlock A B C s k F) : HasBlock A B C s h F :=
  (free_iff A B C s h).mp (reversed hA hB hC (fun t => Fin.elim0 t)
    (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) hk ((free_iff A B C s k).mpr ok))

#print axioms free_iff
#print axioms reverseFree
end RectangularH3.OrbitFixed28.Anchor.Rev32
