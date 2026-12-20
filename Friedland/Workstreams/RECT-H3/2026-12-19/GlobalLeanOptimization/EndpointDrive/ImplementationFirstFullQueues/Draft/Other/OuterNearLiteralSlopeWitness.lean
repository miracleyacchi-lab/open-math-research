import OuterNearCollisionSites
import OuterNearSlopeChoice

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]
variable {M : ℕ}

private def privateSite (e : NearSites I W ↪ Fin M) (p : W × I) : Fin M :=
  e (.inl (.inr p))

omit [Fintype I] [Fintype W] in
private theorem privateSite_inj (e : NearSites I W ↪ Fin M) :
    Function.Injective (privateSite e) := by
  intro p q he
  exact Sum.inr.inj (Sum.inl.inj (e.injective he))

private def code (w : W) : ℕ := (Fintype.equivFin W w).val + 1

private theorem code_inj : Function.Injective (code (W:=W)) := by
  intro w v h
  apply (Fintype.equivFin W).injective
  exact Fin.ext (Nat.add_right_cancel h)

private def slopePair (e : NearSites I W ↪ Fin M) (j : Fin M) : Fin M × ℕ := by
  classical
  exact if h : ∃ p, privateSite e p = j then
    (e (.inl (.inl (Classical.choose h).2)), code (Classical.choose h).1)
  else (j,0)

private theorem slopePair_private (e : NearSites I W ↪ Fin M) (p : W × I) :
    slopePair e (privateSite e p) = (e (.inl (.inl p.2)), code p.1) := by
  classical
  unfold slopePair
  split
  next h =>
    rw [privateSite_inj e (Classical.choose_spec h)]
  next h => exact (h ⟨p,rfl⟩).elim

private theorem slopePair_eval (e : NearSites I W ↪ Fin M) (i : I) :
    slopePair e (e (.inl (.inl i))) = (e (.inl (.inl i)),0) := by
  classical
  unfold slopePair
  split
  next h =>
    have he := Sum.inl.inj (e.injective (Classical.choose_spec h))
    cases he
  next _ => rfl

private theorem slopePair_inj (e : NearSites I W ↪ Fin M) :
    Function.Injective (slopePair e) := by
  classical
  intro j k hjk
  by_cases hj : ∃ p, privateSite e p = j
  · obtain ⟨p,rfl⟩ := hj
    rw [slopePair_private] at hjk
    by_cases hk : ∃ q, privateSite e q = k
    · obtain ⟨q,rfl⟩ := hk
      rw [slopePair_private] at hjk
      have hi := Sum.inl.inj (Sum.inl.inj (e.injective (Prod.mk.inj hjk).1))
      have hw := code_inj (Prod.mk.inj hjk).2
      exact congrArg (privateSite e) (Prod.ext hw hi)
    · rw [slopePair, dif_neg hk] at hjk
      exact (by have h := (Prod.mk.inj hjk).2; simp [code] at h : False).elim
  · rw [slopePair,dif_neg hj] at hjk
    by_cases hk : ∃ q, privateSite e q = k
    · obtain ⟨q,rfl⟩ := hk
      rw [slopePair_private] at hjk
      exact (by have h := (Prod.mk.inj hjk).2; simp [code] at h : False).elim
    · rw [slopePair,dif_neg hk] at hjk
      exact (Prod.mk.inj hjk).1

variable [DecidableEq I] [DecidableEq W]

theorem near_literal_slope_witness (e : NearSites I W ↪ Fin M) :
    ∃ (s v : Fin M → ℂ) (t : I → ℂ) (c₀ : W → ℂ) (ε : ℂ),
      Function.Injective s ∧ ε ≠ 0 ∧
      (∀ i, s ((literalSites e).evaluation i)=t i) ∧
      (∀ w i, s ((literalSites e).privateLabel w i)=t i+c₀ w*ε) ∧
      (∀ i, v ((literalSites e).evaluation i)=0) ∧
      (∀ w i, v ((literalSites e).privateLabel w i)=1) ∧
      (collisionMinor t c₀ ε).det≠0 := by
  classical
  let t : I → ℂ := fun i => ((e (.inl (.inl i))).val : ℂ)
  let c : W → ℂ := fun w => (code w : ℂ)
  let a : Fin M → ℂ := fun j => ((slopePair e j).1.val : ℂ)
  let d : Fin M → ℂ := fun j => ((slopePair e j).2 : ℂ)
  have ht : Function.Injective t := by
    intro i k h
    exact Sum.inl.inj (Sum.inl.inj (e.injective (Fin.ext (Nat.cast_injective h))))
  have hc : ∀ w, c w ≠ 0 := by
    intro w h
    have hz : code w = 0 := Nat.cast_eq_zero.mp h
    simp [code] at hz
  have h : ∀ i j, i ≠ j → a i ≠ a j ∨ d i ≠ d j := by
    intro i j hne
    by_contra! hh
    apply hne
    apply slopePair_inj e
    exact Prod.ext (Fin.ext (Nat.cast_injective hh.1)) (Nat.cast_injective hh.2)
  obtain ⟨ε,hε,hinj,hn⟩ := near_collision_minor_with_actual_slopes t c ht hc a d h
  let s := fun j => a j + d j * ε
  let v : Fin M → ℂ := fun j => if (slopePair e j).2 = 0 then 0 else 1
  refine ⟨s,v,t,c,ε,hinj,hε,?_,?_,?_,?_,hn⟩
  · intro i
    simp [s,a,d,t,literalSites,slopePair_eval]
  · intro w i
    change s (privateSite e (w,i)) = _
    simp [s,a,d,t,c,slopePair_private]
  · intro i
    simp [v,literalSites,slopePair_eval]
  · intro w i
    change v (privateSite e (w,i)) = _
    simp [v,slopePair_private,code]

#print axioms near_literal_slope_witness
end
end RectangularH3.PaperOuter44.Receiver
