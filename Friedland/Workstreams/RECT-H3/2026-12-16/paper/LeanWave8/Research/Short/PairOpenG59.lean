import CrossTuneG59
import AugLowG59
import ReservedDualG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}

theorem recipient_aug_generic {U V : Type*} [Fintype U] [Fintype V]
    (y : U → Vec b) (z : V → Vec c)
    (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z) (i k : Fin a)
    (hk : k ≠ i) (ha : 4 ≤ a)
    (hd : (b-Fintype.card U)+(c-Fintype.card V)=a-1)
    (ystar : Vec b) (hnew : ystar ∉ oldSpace y) :
    Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Surjective ((aug (hardMatrix y z hy hz i k)
        (fun j => C (j.elim (qmap y hy ystar) 0))).map (eval p)).mulVec) := by
  classical
  obtain ⟨p,f,hp,hann,hf⟩ := recipient_witness y z hy hz i k hk ha hd ystar hnew
  apply Contact.generic_surjective
  refine ⟨p,?_⟩
  let Y : Resid b c U V → ℂ := fun j => j.elim (qmap y hy ystar) 0
  let L := (hardMatrix y z hy hz i k).map (eval p)
  have he : (aug (hardMatrix y z hy hz i k) (fun j => C (Y j))).map (eval p) = aug L Y := by
    ext j t
    cases t <;> simp [aug,Matrix.map_apply,L]
  rw [he]
  apply aug_surj L Y (evalLin f) hp
  · have hN := (Fintype.card_congr (diffLabel i k hk)).symm
    simp only [Fintype.card_fin] at hN
    simp only [Fintype.card_sum,Fintype.card_fin,hN,hd]
    omega
  · exact evalLin_ann L f hann
  · simpa [evalLin,Y,Fintype.sum_sum_type] using hf

/-- Genuine paired G59 nonvanishing principal open in the common tilts.
The two diagonal blocks are the actual normalized quotient actions and
the lower-left is the actual reserved-edge signed transfer. This proves
nonvanishing of the pair test, before any cross-pair eta registration. -/
theorem pair_open {UH VH UL VL : Type*}
    [Fintype UH] [Fintype VH] [Fintype UL] [Fintype VL]
    (yH : UH → Vec b) (zH : VH → Vec c) (yL : UL → Vec b) (zL : VL → Vec c)
    (hyH : LinearIndependent ℂ yH) (hzH : LinearIndependent ℂ zH)
    (hyL : LinearIndependent ℂ yL) (hzL : LinearIndependent ℂ zL)
    (i k l m : Fin a) (hk : k ≠ i) (hm : m ≠ l) (ha : 4 ≤ a)
    (hdH : (b-Fintype.card UH)+(c-Fintype.card VH)=a-3)
    (hdL : (b-Fintype.card UL)+(c-Fintype.card VL)=a-1)
    (ystar : Vec b) (zstar : Vec c) (hnew : ystar ∉ oldSpace yL)
    (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ)
    (w : Vec b) (hwH : w ∈ oldSpace yH) (hwL : w ∈ oldSpace yL) (hHy : Hy w ≠ 0)
    (α β : ℂ) (hα : α ≠ 0) :
    Contact.Generic (fun p : TiltPar a b c → ℂ =>
      Function.Surjective ((Matrix.fromBlocks
        (hardMatrix yH zH hyH hzH i k) 0
        (crossed i k Hy Hz α β (fun j => j.elim (qmap yL hyL ystar) 0)
          (fun j => j.elim 0 (qmap zL hzL zstar)))
        (hardMatrix yL zL hyL hzL l m)).map (eval p)).mulVec) := by
  classical
  let H := hardMatrix yH zH hyH hzH i k
  let L := hardMatrix yL zL hyL hzL l m
  let Y : Resid b c UL VL → ℂ := fun j => j.elim (qmap yL hyL ystar) 0
  let Z : Resid b c UL VL → ℂ := fun j => j.elim 0 (qmap zL hzL zstar)
  let Q := crossed i k Hy Hz α β Y Z
  have eH := (Fintype.card_congr (diffLabel i k hk)).symm
  have eL := (Fintype.card_congr (diffLabel l m hm)).symm
  simp only [Fintype.card_fin] at eH eL
  have hd₁ : Fintype.card (Diff i k) = Fintype.card (Resid b c UH VH)+1 := by
    simp only [Resid,Fintype.card_sum,Fintype.card_fin,eH,hdH]
    omega
  have hd₂ : Fintype.card (Resid b c UL VL) = Fintype.card (Diff l m)+1 := by
    simp only [Resid,Fintype.card_sum,Fintype.card_fin,eL,hdL]
    omega
  have gH := hard_high_generic yH zH hyH hzH i k (by
    change Fintype.card (Resid b c UH VH) ≤ Fintype.card (Diff i k)
    omega)
  have gL := hard_low_generic yL zL hyL hzL l m (by
    change Fintype.card (Diff l m) ≤ Fintype.card (Resid b c UL VL)
    omega)
  have gA := recipient_aug_generic yL zL hyL hzL l m hm ha hdL ystar hnew
  obtain ⟨p,⟨hH,hL⟩,hA⟩ := (Contact.Generic.and (Contact.Generic.and gH gL) gA).nonempty
  change Function.Surjective (H.map (eval p)).mulVec at hH
  change Function.Injective (L.map (eval p)).mulVec at hL
  have haug : Function.Surjective (aug (L.map (eval p)) Y).mulVec := by
    have he : aug (L.map (eval p)) Y = (aug L (fun j => C (Y j))).map (eval p) := by
      ext j t
      cases t <;> simp [aug,Matrix.map_apply]
    rw [he]
    exact hA
  have hf := aug_notMem (L.map (eval p)) Y hd₂ haug
  obtain ⟨F,hFY,hF⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf inferInstance
  have hFnull (u : Diff l m → ℂ) : F ((L.map (eval p)).mulVec u) = 0 := by
    have hh := Submodule.mem_map_of_mem
      (show (L.map (eval p)).mulVec u ∈ LinearMap.range (L.map (eval p)).mulVecLin from ⟨u,rfl⟩)
      (f := F)
    rwa [hF,Submodule.mem_bot] at hh
  have hD := ranknull_high (H.map (eval p)) hH hd₁
  have hker : LinearMap.ker (H.map (eval p)).mulVecLin ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hD
    omega
  have hu : ∃ u ∈ LinearMap.ker (H.map (eval p)).mulVecLin, u ≠ 0 := by
    by_contra! hn
    apply hker
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    exact hn u hu
  obtain ⟨u,hu,hNu⟩ := hu
  have hq : ∃ q, u q ≠ 0 := by
    by_contra! hn
    exact hNu (funext hn)
  obtain ⟨q,hq⟩ := hq
  let δ := α * Hy w * (slope q.val-slope i)⁻¹ * u q * F Y
  have hδ : δ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hHy)
      (inv_ne_zero (slope_sub_ne q.property.1))) hq) hFY
  obtain ⟨t,ht⟩ : ∃ t : ℂ, F ((Q.map (eval p)).mulVec u) + t*δ ≠ 0 := by
    by_cases h : F ((Q.map (eval p)).mulVec u)=0
    · exact ⟨1,by simpa [h] using hδ⟩
    · exact ⟨0,by simpa using h⟩
  let p' := updateTilt p q.val w t
  have eqH : H.map (eval p') = H.map (eval p) := update_hardMatrix yH zH hyH hzH p _ _ _ _ _ hwH
  have eqL : L.map (eval p') = L.map (eval p) := update_hardMatrix yL zL hyL hzL p _ _ _ _ _ hwL
  have hc' : F ((Q.map (eval p')).mulVec u) ≠ 0 := by
    change F (((crossed i k Hy Hz α β Y Z).map (eval (updateTilt p q.val w t))).mulVec u) ≠ 0
    rw [crossed_mul_update,map_add,map_smul,smul_eq_mul]
    simpa only [δ,mul_assoc] using ht
  apply Contact.generic_surjective
  refine ⟨p',?_⟩
  change Function.Surjective ((Matrix.fromBlocks H 0 Q L).map (eval p')).mulVec
  have hb : (Matrix.fromBlocks H 0 Q L).map (eval p') =
      Matrix.fromBlocks (H.map (eval p')) 0 (Q.map (eval p')) (L.map (eval p')) := by
    ext j t
    cases j <;> cases t <;> simp [Matrix.fromBlocks,Matrix.map_apply]
  rw [hb,eqH,eqL]
  exact pair_block_surj _ _ _ hH u (LinearMap.mem_ker.mp hu) (ranknull_low _ hL hd₂) F hFnull hc'
#print axioms recipient_aug_generic
#print axioms pair_open
end
end RectangularH3.G59
