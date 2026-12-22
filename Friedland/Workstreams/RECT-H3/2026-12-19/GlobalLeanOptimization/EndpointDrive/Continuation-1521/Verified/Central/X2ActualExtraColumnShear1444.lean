import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace RectangularH3.X2
open Module Submodule
variable {k B E H I : Type*} [Field k] [Fintype B] [Fintype E]
  [AddCommGroup H] [Module k H]

/-- Complete the unused literal nonbasic slots by an invertible change
of the actual owner frame. It fixes the entire basic coordinate plane,
hence every basic-supported W, W′, WC, and any diagonal acting on them.
Protected extra columns remain exactly the old vectors, not merely their
projections. Only use for a receiver on which the basics are already onto. -/
theorem actual_unused_extra_column_shear1444
    (U : Submodule k H) (P : H →ₗ[k] (I→k))
    (Ψ : (B⊕E→k) ≃ₗ[k] U)
    (hB : Function.Surjective (fun x : B→k => P (Ψ (Sum.elim x (fun _ : E => 0)))))
    (keep : Finset E) (y : E → I→k)
    (hy : ∀ e ∈ keep, y e = P (Ψ (Pi.basisFun k (B⊕E) (.inr e)))) :
    ∃ Ψ' : (B⊕E→k) ≃ₗ[k] U,
      (∀ x, (∀ e : E, x (.inr e)=0) → Ψ' x = Ψ x) ∧
      (∀ e ∈ keep, Ψ' (Pi.basisFun k (B⊕E) (.inr e)) = Ψ (Pi.basisFun k (B⊕E) (.inr e))) ∧
      ∀ e, P (Ψ' (Pi.basisFun k (B⊕E) (.inr e))) = y e := by
  classical
  let z (e : E) := Pi.basisFun k (B⊕E) (.inr e)
  let v (e : E) : B→k := if e∈keep then 0 else (hB (y e-P (Ψ (z e)))).choose
  have hv (e : E) : P (Ψ (Sum.elim (v e) (fun _ : E=>0))) = y e-P (Ψ (z e)) := by
    by_cases he : e∈keep
    · have hy' : y e=P (Ψ (z e)) := hy e he
      rw [show v e=0 from if_pos he,hy',sub_self]
      have hz₀ : Sum.elim (0 : B→k) (fun _ : E=>0) = 0 :=
        funext fun a => by cases a <;> rfl
      rw [hz₀,map_zero]
      exact P.map_zero
    · simpa only [v,if_neg he] using (hB (y e-P (Ψ (z e)))).choose_spec
  let T := Fintype.linearCombination k v
  let b (x : B⊕E→k) := x ∘ Sum.inl
  let e (x : B⊕E→k) := x ∘ Sum.inr
  let S : (B⊕E→k) ≃ₗ[k] (B⊕E→k) :=
    { toFun := fun x => Sum.elim (b x + T (e x)) (e x)
      invFun := fun x => Sum.elim (b x - T (e x)) (e x)
      left_inv := by
        intro x
        funext j
        cases j with
        | inl j => exact add_sub_cancel_right (b x j) (T (e x) j)
        | inr j => rfl
      right_inv := by
        intro x
        funext j
        cases j with
        | inl j => exact sub_add_cancel (b x j) (T (e x) j)
        | inr j => rfl
      map_add' := by
        intro x t
        funext j
        cases j with
        | inl j =>
          change (b x j+b t j) + (T (e x+e t)) j =
            (b x j+T (e x) j)+(b t j+T (e t) j)
          rw [map_add,Pi.add_apply,add_add_add_comm]
        | inr j => rfl
      map_smul' := by
        intro s x
        funext j
        cases j with
        | inl j =>
          change s • (b x j) + T (s • e x) j = s • (b x j+T (e x) j)
          rw [map_smul,Pi.smul_apply,smul_add]
        | inr j => rfl }
  have hSz (j : E) : S (z j) = z j+Sum.elim (v j) (fun _ : E=>0) := by
    have he : e (z j)=Pi.single j 1 := by funext l; simp [e,z,Pi.basisFun_apply,Pi.single_apply]
    funext l
    cases l with
    | inl l =>
      change b (z j) l + T (e (z j)) l = z j (.inl l)+v j l
      change b (z j) l + T (e (z j)) l = b (z j) l+v j l
      rw [he]
      simp [T,Fintype.linearCombination_apply_single]
    | inr l => change z j (.inr l) = z j (.inr l) + 0; rw [add_zero]
  refine ⟨S.trans Ψ,?_,?_,?_⟩
  · intro x hx
    have hE : e x=0 := funext hx
    change Ψ (S x)=Ψ x
    congr 1
    funext j
    cases j with
    | inl j =>
      change b x j + T (e x) j = x (.inl j)
      rw [hE,map_zero,Pi.zero_apply,add_zero]
      rfl
    | inr j => rfl
  · intro j hj
    change Ψ (S (z j))=Ψ (z j)
    rw [hSz,show v j=0 from if_pos hj]
    congr 1
    funext a
    cases a <;> simp
  · intro j
    change P (Ψ (S (z j))) = y j
    rw [hSz,map_add]
    change P ((Ψ (z j) : H) + (Ψ (Sum.elim (v j) (fun _ : E=>0)) : H))=_
    rw [map_add,hv]
    rw [add_comm,sub_add_cancel]

#print axioms actual_unused_extra_column_shear1444
end RectangularH3.X2
