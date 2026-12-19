import CoreFanHigherPrefix352
import CoreFanHigherTransport218

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

theorem higherFirstBase_onto353 {I V D : Type} [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
    (F : V →ₗ[ℂ] ((I → V) × D)) (E : I → V ≃ₗ[ℂ] V)
    (onto : Function.Surjective (higherProjection211 F)) :
    Function.Surjective (higherFirstBase216 F E) := by
  rintro ⟨x,y⟩
  obtain ⟨v,hv⟩ := onto y
  let z : (I → V) × V := (fun i => (E i).symm (x i-higherBlock211 F i v),v)
  refine ⟨higherOptionRows213 (K:=ℂ) z,?_⟩
  rw [higherFirstBase216,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,higherFirstRecord_apply211]
  apply Prod.ext
  · funext i
    change E i ((E i).symm (x i-higherBlock211 F i v)) + higherBlock211 F i v = x i
    simp
  · exact hv

def higherOutRead353 {m B D : ℕ} :
    (((Fin m → Fin B → ℂ) × (Fin D → ℂ))) ≃ₗ[ℂ]
      (((Fin m × Fin B) ⊕ Fin D) → ℂ) where
  toFun v := Sum.elim (fun ij => v.1 ij.1 ij.2) v.2
  invFun v := (fun i j => v (.inl (i,j)), fun j => v (.inr j))
  left_inv _ := rfl
  right_inv _ := funext fun j => by cases j <;> rfl
  map_add' _ _ := funext fun j => by cases j <;> rfl
  map_smul' _ _ := funext fun j => by cases j <;> rfl

theorem higherRowWitness_spanning353 {m N B p E : ℕ} {Q : Type}
    [Fintype Q] [DecidableEq Q]
    (e : HigherRows213 (Option (Fin m)) N ≃ Fin p)
    (u : Fin (m+1) ≃ Option (Fin m))
    (base : (Option (Fin m) → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (first : Option (Fin m)) (donor : ℕ → Option (Fin m))
    (A : ℕ → Module.End ℂ (Fin B → ℂ)) (hbase : Function.Surjective base)
    (hQ : Fintype.card Q=E)
    (hf : HigherAllProducts213 (higherOneMarkedRows214 base first donor A N)) :
    let f := higherOneMarkedRows214 base first donor A N
    let core := u.toEmbedding.trans ((higherPrefixEmbedding352 (m:=m) (N:=N)).trans e.toEmbedding)
    ∃ W : CoreFanBaseWitness199 (B:=B) (E:=E) Q core, W.M = higherRowsMatrix351 e f := by
  let f := higherOneMarkedRows214 base first donor A N
  let c := (higherPrefixEmbedding352 (m:=m) (N:=N)).trans e.toEmbedding
  let core := u.toEmbedding.trans c
  have h := higherRows_prefix_spans352 e base first donor A hbase
  let M : Matrix Q (Option (Fin m) × Fin B) ℂ :=
    Matrix.of (fun q (ij : Option (Fin m) × Fin B) => higherRowsMatrix351 e f (c ij.1) q ij.2)
  let v := Equiv.prodCongr u (Equiv.refl (Fin B))
  apply higherRows_witness351 e f hf hQ core
  intro z
  obtain ⟨x,hx⟩ := h z
  change M.mulVec x = z at hx
  refine ⟨x ∘ v,?_⟩
  change (M.submatrix (Equiv.refl Q) v).mulVec (x ∘ v) = z
  rw [Matrix.submatrix_mulVec_equiv]
  simpa only [Function.comp_def,v,Equiv.apply_symm_apply,Equiv.refl_apply] using hx

#print axioms higherFirstBase_onto353
#print axioms higherRowWitness_spanning353
end
end RectangularH3.FortyEight.SmallWide
