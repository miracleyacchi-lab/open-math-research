import OuterNearFullOwnerInstall

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {a M B C R N : ℕ}

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
/-- Membership of every selected collision row in the actual tangent transfer
on the full R-mark roster. Its charge is computed from the physical Y(f w)
row, rather than posited as a separate existential. -/
theorem near_literal_group_transfer
    (ha : 0<a) (h : Fin a) (e : NearSites I W ↪ Fin M)
    (β : Fin M ↪ Fin B) (p : W ↪ Fin N)
    (x f V : ListOf R a) (y : ListOf R B) (z : ListOf R C)
    (s : Fin R → ℂ) (v : Fin M → ℂ) (src : Fin M → Fin R)
    (full : Fin N → Fin R)
    (hx : ∀ j, x (src j)=axis h)
    (hf : ∀ j, f (src j)=axis (nearNext ha h 1))
    (hfull : ∀ j, x (full j)=axis (nearNext ha h 1))
    (hy : ∀ j, y (src j)=axis (β j))
    (hband : ∀ w, y (full (p w))=standingBand e β w)
    (hs : Function.Injective (s ∘ src))
    (hV : ∀ j, V (src j)=v j • axis (nearNext ha h 3))
    (q : CollisionIndex I W) :
    box (axis (nearNext ha h 3)) (collisionPhysical (literalSites e) y src s v q)
      (z (src (Sum.elim (literalSites e).evaluation (fun q => (literalSites e).evaluation q.2) q))) ∈
        transfer x y z f s V := by
  classical
  refine collision_physical_mem ha h (literalSites e) x f y z s V src full v
    (fun w j => if j=p w then (-1:ℂ) else 0) hx hf hfull hs hV ?_ q
  intro w
  simp_rw [hy]
  exact literal_full_owner_charge e β p (y ∘ full) hband w

#print axioms near_literal_group_transfer
end
end RectangularH3.PaperOuter44.Receiver
