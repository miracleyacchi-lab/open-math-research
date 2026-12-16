import ShearPatch32
import ShearOneDebt33

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
open ModTwo
variable {n d f u m : ℕ}

theorem rem_reserved (E : (Fin u × Fin 3 ⊕ Fin m) ≃ Option (Fin d)) :
    ∃ r : Option (Fin d) → Fin (ModTwo.t n),
      r none=part n 4 ∧ (∀ i, fixed n≠r i) ∧
        ∀ k, Function.Injective (fun i => r (E (.inl (k,i)))) := by
  let C : (Fin u × Fin 3 ⊕ Fin m) → Fin 3 := Sum.elim Prod.snd (fun _ => 0)
  let A := Equiv.swap (C (E.symm none)) (0:Fin 3)
  let r := fun i => target n (A (C (E.symm i)))
  refine ⟨r,?_,fun _ => target_ne n _,?_⟩
  · unfold r A
    rw [Equiv.swap_apply_left]
    rfl
  intro k i j h
  have H := A.injective ((target n).injective h)
  simpa only [Equiv.symm_apply_apply,C,Sum.elim_inl] using H

theorem rem_pay {r : Option (Fin d) → Fin (ModTwo.t n)}
    (r0 : r none=part n 4) (a : Fin (ModTwo.t n))
    (E : (Fin u × Fin 3 ⊕ Fin m) ≃ Option (Fin d))
    (hr : ∀ k, Function.Injective (fun i => r (E (.inl (k,i))))) :
    Pack (u*2+m) (fun S : Lab (ModTwo.t n) d f => Owned a S →
      (∀ i j, r i≠r j → DebtPaid S (r i) (due n j)) → ∀ i, DebtPaid S (r i) (due n i)) := by
  have ne (i : Option (Fin d)) (b) : Sum.inl (r i)≠due n i b := by
    cases i with
    | some p => intro e;cases e
    | none =>
      rw [r0]
      cases b <;> simp [due,part,(node n).injective.eq_iff]
  let z (k : Fin u) : Fin 3 ↪ Fin (ModTwo.t n) := ⟨fun i => r (E (.inl (k,i))),hr k⟩
  let v (k : Fin u) (i : Fin 3) := due n (E (.inl (k,i)))
  have P := Pack.each (n:=2) (R:=fun k : Fin u => fun S : Lab (ModTwo.t n) d f => Owned a S →
    (∀ i j, i≠j → DebtPaid S (z k i) (v k j)) → ∀ i, DebtPaid S (z k i) (v k i))
    (fun k => settle a (z k) (v k) (fun i b => ne (E (.inl (k,i))) b))
  have Q := Pack.each (n:=1) (R:=fun k : Fin m => fun S : Lab (ModTwo.t n) d f =>
    Owned a S → DebtPaid S (r (E (.inr k))) (due n (E (.inr k))))
    (fun k => settle_one a _ _ (ne (E (.inr k))))
  rw [Fintype.card_fin] at P
  rw [Fintype.card_fin,Nat.mul_one] at Q
  apply (P.zip Q).map
  rintro S ⟨p,q⟩ H h i
  obtain ⟨⟨k,l⟩|k,rfl⟩ := E.surjective i
  · exact p k H (fun i j hij => h _ _ ((hr k).ne hij)) l
  · exact q k H

#print axioms rem_reserved
#print axioms rem_pay
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
