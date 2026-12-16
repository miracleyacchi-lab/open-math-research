import AnnDimension

/-! The rank-one radial points generically impose exactly one independent
equation per label, witnessed by distinct basis pairs. -/
namespace RectangularH3.Gale
open Nodal MvPolynomial
noncomputable section

variable {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]

def radM : Matrix R (B × A) (MvPolynomial (Vars A B R) ℂ) :=
  fun p (j,i) => X (p,.inr j) * X (p,.inl i)

omit [Fintype R] in
theorem rad_action (z : Vars A B R → ℂ) (F : B × A → ℂ) (p : R) :
    ((radM.map (eval z)).mulVec F) p =
      radial (fun q i => z (q,.inl i)) (fun q j => z (q,.inr j)) (fun j i => F (j,i)) p := by
  simp only [radM,Matrix.mulVec,Matrix.map_apply,dotProduct,Fintype.sum_prod_type,
    MvPolynomial.eval_X,map_mul,radial,Finset.mul_sum,mul_assoc]

theorem generic_radial (hcard : Fintype.card R ≤ Fintype.card A * Fintype.card B) :
    Contact.Generic (fun z : Vars A B R → ℂ => Function.Surjective (radM.map (eval z)).mulVec) := by
  classical
  obtain ⟨e⟩ : Nonempty (R ↪ B × A) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_prod,Nat.mul_comm])
  let z : Vars A B R → ℂ := fun (p,t) =>
    t.elim (fun i => if i = (e p).2 then 1 else 0) (fun j => if j = (e p).1 then 1 else 0)
  apply Contact.generic_surjective
  refine ⟨z,fun u => ⟨Function.extend e u 0,?_⟩⟩
  funext p
  rw [rad_action]
  have he := e.injective.extend_apply u 0 p
  simpa [radial,z,ite_mul] using he

def radSpace (z : Vars A B R → ℂ) :=
  LinearMap.ker (radM.map (eval z)).mulVecLin

theorem radSpace_dim (z : Vars A B R → ℂ) (h : Function.Surjective (radM.map (eval z)).mulVec) :
    Module.finrank ℂ (radSpace z) = Fintype.card A * Fintype.card B - Fintype.card R := by
  have H := (radM.map (eval z)).mulVecLin.finrank_range_add_finrank_ker
  have hs : LinearMap.range (radM.map (eval z)).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact h
  rw [hs,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod] at H
  unfold radSpace
  rw [Nat.mul_comm]
  omega

#print axioms generic_radial
#print axioms radSpace_dim
end
end RectangularH3.Gale
