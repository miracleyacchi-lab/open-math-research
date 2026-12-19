import CoreFanWeightedCanonicalGauge430
import CoreFanWeightedTensorQuot431
import CoreFanWeightedShortRankUniform432

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped Matrix TensorProduct BigOperators
noncomputable section
variable {a b c r : ℕ} {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype T] [DecidableEq T]
local notation "A" => Arm293 a b c r
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_canonical_short433
    (e : I ⊕ J ≃ Fiber293 a b c) (t : T ↪ Fin r)
    (hD : fanRawPolyDen307 (r:=r) e≠0) (hab : a≤b)
    (outside : Fin a ↪ {i : Fin r // i ∉ Set.range t})
    {N : T → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)] :
    Generic (fun z : A ⊕ J → ℂ =>
      let m := literalMarkOf294 (z ∘ Sum.inl)
      let f := fanRawWord307 (r:=r) e
      let L (i : T) := range ((fanWeightedLocalImage430 (z ∘ Sum.inl) (t i)).domRestrict
        (ker ((extendedBorder308 Sum.inl f (t i)).map (eval z)).mulVecLin))
      (literalJac293 m)*ᵥ(fun p => eval z (f p))=0 →
      ∀ G : Module.Dual ℂ V, G≠0 →
        G∈(extendedContact308 Sum.inl f z).dualAnnihilator →
        (∀ i, G∈(range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval z)).mulVecLin).dualAnnihilator) →
        LinearIndependent ℂ (fun i => m.x (t i)) → LinearIndependent ℂ (fun i => m.y (t i)) →
      ∀ (p : T → Fin a) (q : T → Fin b),
        (∀ i, m.x (t i) (p i)≠0) → (∀ i, m.y (t i) (q i)≠0) →
      ∀ Q : ∀ i, (Fin b → ℂ) →ₗ[ℂ] N i,
        (∀ i, ker (Q i)=extendedLow309 Sum.inl f z (t i)) →
        (∀ i, LinearIndependent ℂ (fun j : {j : T // j≠i} => Q i (m.y (t j)))) →
        (∑ i, finrank ℂ (L i)) ≤ finrank ℂ ↥(⨆ i, L i)) := by
  classical
  apply (fan_weighted_short_rank_uniform432 e t hD hab outside).mono
  intro z hz
  dsimp only at hz ⊢
  intro hf G hG hZ hZi hX hY p q hp hq Q hQ hInd
  let m := literalMarkOf294 (z ∘ Sum.inl)
  let f := fanRawWord307 (r:=r) e
  let R := rawRadialSpan313 (z ∘ Sum.inl)
  let B (i : T) := ker ((extendedBorder308 Sum.inl f (t i)).map (eval z)).mulVecLin
  let F (i : T) := (fanWeightedLocalImage430 (z ∘ Sum.inl) (t i)).domRestrict (B i)
  let L (i : T) := range (F i)
  choose W hW using fun i => fan_weighted_canonical_gauge430 Sum.inl f z (t i) hf (p i) (q i) (hp i) (hq i)
  let u (i : T) : L i →ₗ[ℂ] (Fin a → ℂ) :=
    { toFun := fun d p => (W i d).val (.inl (.inl p)), map_add' := by intros; rw [map_add]; rfl, map_smul' := by intros; rw [map_smul]; rfl }
  let v (i : T) : L i →ₗ[ℂ] (Fin b → ℂ) :=
    { toFun := fun d q => (W i d).val (.inl (.inr q)), map_add' := by intros; rw [map_add]; rfl, map_smul' := by intros; rw [map_smul]; rfl }
  let gx (i : T) := (m.x (t i) (p i))⁻¹ • LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin a => ℂ) (p i)
  let gy (i : T) := (m.y (t i) (q i))⁻¹ • LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin b => ℂ) (q i)
  have hPair (i : T) : Function.Injective ((u i).prod (v i)) := by
    intro d d' hh
    have h1 : u i d=u i d' := congrArg Prod.fst hh
    have h2 : v i d=v i d' := congrArg Prod.snd hh
    apply Subtype.ext
    rw [← (hW i d).1,← (hW i d').1]
    apply congrArg R.mkQ
    funext j
    change (((contactImagePoly300 (t i)).map (eval (z ∘ Sum.inl)))*ᵥ (W i d).val) j =
      (((contactImagePoly300 (t i)).map (eval (z ∘ Sum.inl)))*ᵥ (W i d').val) j
    rw [contact_image_eval300,contact_image_eval300]
    change u i d j.1 * _ + _ * v i d j.2 = u i d' j.1 * _ + _ * v i d' j.2
    rw [h1,h2]
  let D := (⨆ i, L i)
  refine (hz (fun i => L i) N G hG hZ hZi (fun i => (B i).subtype.comp (W i)) u v
    (fun i w => mem_ker.mp (W i w).property) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    hPair hX hY gx gy ?_ ?_ ?_ ?_ Q hQ hInd (D.comap (fanWeightedTensorQuot431 R)) ?_).trans
      (fan_weighted_tensor_quot_finrank431 R D)
  · intro i
    exact inv_mul_cancel₀ (hp i)
  · intro i
    exact inv_mul_cancel₀ (hq i)
  · intro i d
    change (m.x (t i) (p i))⁻¹ * (W i d).val (.inl (.inl (p i)))=0
    rw [(hW i d).2.1,mul_zero]
  · intro i d
    change (m.y (t i) (q i))⁻¹ * (W i d).val (.inl (.inr (q i)))=0
    rw [(hW i d).2.2,mul_zero]
  · intro i d
    change R.mkQ (actualPairTensor423 a b (u i d ⊗ₜ[ℂ] m.y (t i) + m.x (t i) ⊗ₜ[ℂ] v i d))∈D
    have he : actualPairTensor423 a b (u i d ⊗ₜ[ℂ] m.y (t i) + m.x (t i) ⊗ₜ[ℂ] v i d) =
      ((contactImagePoly300 (t i)).map (eval (z ∘ Sum.inl)))*ᵥ (W i d).val := by
      funext j
      simp only [map_add,Pi.add_apply,actual_pair_tensor_tmul423,contact_image_eval300,u,v,m]
      rfl
    rw [he]
    change F i (W i d)∈D
    exact le_iSup L i ⟨W i d,rfl⟩

#print axioms fan_weighted_canonical_short433
end
end RectangularH3.FortyEight.SmallWide
