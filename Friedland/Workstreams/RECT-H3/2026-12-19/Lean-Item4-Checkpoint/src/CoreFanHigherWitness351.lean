import CoreFanHigherEndpointRead217
import CoreFanSameBase199

/-! Read the untouched rank-one kernel basis of HIGHER in the physical
matrix convention consumed by the reserve theorem. The only extra input
is that the chosen base rows span; they will be the original h rows. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped BigOperators
noncomputable section

def higherRowsRead351 {I : Type} {B p : ℕ} (e : I ≃ Fin p) :
    (Fin p × Fin B → ℂ) ≃ₗ[ℂ] (I → Fin B → ℂ) where
  toFun x i j := x (e i,j)
  invFun x ij := x (e.symm ij.1) ij.2
  left_inv x := by ext ⟨i,j⟩; simp
  right_inv x := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def higherRowsMatrix351 {I Q : Type} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    {p B : ℕ} (e : I ≃ Fin p) (f : (I → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ)) :
    Fin p → Matrix Q (Fin B) ℂ :=
  fun i => LinearMap.toMatrix' (f.comp (LinearMap.single ℂ (fun _ : I => Fin B → ℂ) (e.symm i)))

theorem higherRowsMatrix_row351 {I Q : Type} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    {p B : ℕ} (e : I ≃ Fin p) (f : (I → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (i : Fin p) (v : Fin B → ℂ) :
    (higherRowsMatrix351 e f i).mulVecLin v = f (Pi.single (e.symm i) v) := by
  change (Matrix.toLin' (LinearMap.toMatrix' (f.comp (LinearMap.single ℂ
    (fun _ : I => Fin B → ℂ) (e.symm i))))) v = f (Pi.single (e.symm i) v)
  simp only [Matrix.toLin'_toMatrix',LinearMap.comp_apply,LinearMap.single_apply]

theorem higherRowsMatrix_map351 {I Q : Type} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    {p B : ℕ} (e : I ≃ Fin p) (f : (I → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ)) :
    coreBlockMap196 (fun i => (higherRowsMatrix351 e f i).mulVecLin) =
      f.comp (higherRowsRead351 e).toLinearMap := by
  apply LinearMap.ext
  intro x
  rw [coreBlockMap_apply197]
  simp only [higherRowsMatrix_row351,←map_sum, LinearMap.comp_apply]
  congr 1
  funext i j
  change (∑ t : Fin p, (Pi.single (e.symm t) (fun z : Fin B => x (t,z)) : I → Fin B → ℂ)) i j = x (e i,j)
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single (e i)]
  · rw [e.symm_apply_apply,Pi.single_eq_same]
  · intro t _ ht
    have hne : i ≠ e.symm t := by
      intro h'
      apply ht
      rw [h',e.apply_symm_apply]
    simp only [Pi.single_eq_of_ne hne,Pi.zero_apply]
  · simp

theorem higherRows_witness351 {I Q : Type} [DecidableEq I] [Fintype Q] [DecidableEq Q]
    {p h B E : ℕ} (e : I ≃ Fin p) (f : (I → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (hf : HigherAllProducts213 f) (hQ : Fintype.card Q=E)
    (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.of (fun j (v : Fin h × Fin B) => higherRowsMatrix351 e f (core v.1) j v.2)).mulVec) :
    ∃ W : CoreFanBaseWitness199 (B:=B) (E:=E) Q core, W.M = higherRowsMatrix351 e f := by
  classical
  let r := higherRowsRead351 (B:=B) e
  let g := f.comp r.toLinearMap
  have hs : Function.Surjective g := hf.1.comp r.surjective
  obtain ⟨J,b,hb⟩ := hf.2
  let ev : LinearMap.ker f ≃ₗ[ℂ] LinearMap.ker g :=
    { toFun := fun x => ⟨r.symm x, by
        have hx := LinearMap.mem_ker.mp x.property
        rwa [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]⟩
      invFun := fun x => ⟨r x, x.property⟩
      left_inv := fun x => Subtype.ext (r.apply_symm_apply x)
      right_inv := fun x => Subtype.ext (r.symm_apply_apply x)
      map_add' := fun x y => Subtype.ext (map_add r.symm x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul r.symm a x.val) }
  let b' := b.map ev
  have : Finite J := Module.Finite.finite_basis b'
  let : Fintype J := Fintype.ofFinite J
  have hdim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_eq_card_basis b'] at hdim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,hQ] at hdim
  let u : Fin (p*B-E) ≃ J := (finCongr (show p*B-E=Fintype.card J by omega)).trans
    (Fintype.equivFin J).symm
  choose a v hav using hb
  have hp (i : Fin (p*B-E)) :
      (b' (u i)).val = productVector196 (a (u i) ∘ e.symm) (v (u i)) := by
    rw [Basis.map_apply]
    change r.symm ((b (u i)).val) = _
    rw [hav]
    rfl
  let W : CoreFanBaseWitness199 (B:=B) (E:=E) Q core :=
    ⟨higherRowsMatrix351 e f,fun i => a (u i) ∘ e.symm,fun i => v (u i),onto,
      ?_,?_⟩
  · exact ⟨W,rfl⟩
  · simp only [←hp]
    exact ((b'.linearIndependent.map' (LinearMap.ker g).subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp
      u u.injective)
  · intro i
    rw [←hp,higherRowsMatrix_map351]
    exact LinearMap.mem_ker.mp (b' (u i)).property

#print axioms higherRows_witness351
end
end RectangularH3.FortyEight.SmallWide
