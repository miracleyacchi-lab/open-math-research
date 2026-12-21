import X2OntoShortWitness0245
import X2LiteralLeadingCoefficient0203
import X2PhysicalCoreRank0134

namespace RectangularH3.X2
open TensorProduct LinearMap RectangularH3.X1
open scoped BigOperators

variable {k B E I J U D Z : Type*} [Field k] [Fintype B] [Fintype E]
variable [Fintype I] [Fintype J] [DecidableEq J] [Fintype D]
variable [AddCommGroup Z] [Module k Z]

noncomputable def originalCoordinate0245 {L : Type*} (l : L) : L → k := by
  classical
  exact Pi.single l 1

/-- Literal reduced-receiver short witness (69). The coefficient basis
uses only original basic marks; evaluated supplementary marks remain
their separate original labels. This is not a simultaneous incidence
construction for the other receivers. -/
theorem literal_short_leading_onto_projected_rank_0245
    (sl : B ⊕ E → k) (eval : U → B ⊕ E)
    (z : B ⊕ E → J → k) (third : (J → k) →ₗ[k] Z) (w : D → B → k)
    (hsl : Function.Injective sl)
    (hw : LinearIndependent k w) (hm : ∀ d, ∑ l, w d l = 0)
    (hz : LinearIndependent k (third ∘ z ∘ eval))
    (hK : 1 + Fintype.card D ≤ Module.finrank k (I → k))
    (hOwner : Module.finrank k (I → k) ≤ Module.finrank k (B ⊕ E → k)) :
    ∃ (Q : LiteralDonor0134 k B E I J) (Y : (B ⊕ E → k) →ₗ[k] (I → k)),
      Function.Surjective Y ∧ Q.y = Y ∘ originalCoordinate0245 ∧
      Q.slope = sl ∧ Q.speed = sl ∧ Q.z = z ∧
      LinearIndependent k
        (TensorProduct.map (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
          actualReceiverEquiv0134.symm ∘ (fun a : Sigma (fun _ : U => Option D) =>
            match a.2 with
            | none => ordinary0134 Q (eval a.1)
            | some d => primaryDifference0134 Q (eval a.1) (w d))) := by
  classical
  let unit : (B ⊕ E) → B ⊕ E → k := originalCoordinate0245
  let extW (d : D) : B ⊕ E → k := ∑ l, w d l • unit (.inl l)
  let mass : (B ⊕ E → k) →ₗ[k] k :=
    { toFun := fun u => ∑ l, u l
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c u => by
        change (∑ l, c * u l) = c * ∑ l, u l
        exact (Finset.mul_sum Finset.univ u c).symm }
  let readB : (B ⊕ E → k) →ₗ[k] (B → k) :=
    { toFun := fun u b => u (.inl b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hRead (d : D) (b : B) : readB (extW d) b = w d b := by
    change (∑ l, w d l • unit (.inl l)) (.inl b) = w d b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unit, originalCoordinate0245, Pi.single_apply,
      Sum.inl.injEq]
    simp
  have he : readB ∘ extW = w := funext fun d => funext (hRead d)
  have hwE : LinearIndependent k extW := by
    apply LinearIndependent.of_comp readB
    rwa [he]
  have hOne (l : B ⊕ E) : mass (unit l) = 1 := by
    change (∑ j, originalCoordinate0245 l j) = 1
    unfold originalCoordinate0245
    exact Fintype.sum_pi_single l (1:k)
  have hmE (d : D) : mass (extW d) = 0 := by
    simp only [extW,map_sum,map_smul,hOne,smul_eq_mul,mul_one,hm]
  obtain ⟨Y,hY,hy⟩ := leading_short_bank_onto_witness_0245 mass extW
    (unit ∘ eval) (third ∘ z ∘ eval) (fun i d => primaryShortDiag0203 (w d) (eval i))
    hwE hmE (fun i => hOne (eval i)) hz hK hOwner
  let Q : LiteralDonor0134 k B E I J := ⟨sl,sl,Y ∘ unit,z⟩
  have hYw (d : D) : (∑ l, w d l • Q.y (.inl l)) = Y (extW d) := by
    simp only [Q,Function.comp_apply,extW,map_sum,map_smul]
  have hmap : actualReceiverEquiv0134 ∘ (fun u : Sigma (fun _ : U => Option D) =>
        (match u.2 with
         | none => Y ((unit ∘ eval) u.1)
         | some d => Y (extW d - primaryShortDiag0203 (w d) (eval u.1) •
             (unit ∘ eval) u.1)) ⊗ₜ[k] (z ∘ eval) u.1)
      = fun a : Sigma (fun _ : U => Option D) =>
        match a.2 with
        | none => ordinary0134 Q (eval a.1)
        | some d => primaryDifference0134 Q (eval a.1) (w d) := by
    funext a u
    obtain ⟨i,j⟩ := a
    cases j with
    | none => exact actual_receiver_tmul_0134 _ _ _
    | some d =>
      change actualReceiverEquiv0134
        (Y (extW d - primaryShortDiag0203 (w d) (eval i) • unit (eval i))
          ⊗ₜ[k] z (eval i)) u = primaryDifference0134 Q (eval i) (w d) u
      rw [actual_receiver_tmul_0134,primary_difference_eq_free_shear_0203 Q hsl rfl]
      rw [freeThirdColumn_apply0134,hYw,map_sub,map_smul]
      rfl
  refine ⟨Q,Y,hY,rfl,rfl,rfl,rfl,?_⟩
  rw [← hmap]
  have hproj : TensorProduct.map (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
      actualReceiverEquiv0134.symm ∘ (actualReceiverEquiv0134 ∘
        (fun u : Sigma (fun _ : U => Option D) =>
          (match u.2 with
           | none => Y ((unit ∘ eval) u.1)
           | some d => Y (extW d - primaryShortDiag0203 (w d) (eval u.1) •
               (unit ∘ eval) u.1)) ⊗ₜ[k] (z ∘ eval) u.1))
    = (fun u : Sigma (fun _ : U => Option D) =>
          (match u.2 with
           | none => Y ((unit ∘ eval) u.1)
           | some d => Y (extW d - primaryShortDiag0203 (w d) (eval u.1) •
               (unit ∘ eval) u.1)) ⊗ₜ[k] (third ∘ z ∘ eval) u.1) := by
    funext u
    simp only [Function.comp_apply,LinearEquiv.symm_apply_apply,
      TensorProduct.map_tmul,LinearMap.id_apply]
  rw [hproj]
  exact hy

end RectangularH3.X2
#print axioms RectangularH3.X2.literal_short_leading_onto_projected_rank_0245
