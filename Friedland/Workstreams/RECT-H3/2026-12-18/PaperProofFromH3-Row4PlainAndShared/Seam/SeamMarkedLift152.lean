import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Projection

/-! The actual basis lift in REP §4, SIX_GATES §3.1 and NINE_TWENTYFOUR §4.
The prescribed source projective map is surjective on all labels; it need
not be surjective on the core. No ordinary completion or Hall statement
is packaged here. -/
namespace RectangularH3.SmallWide.Deficient152

open LinearMap Submodule Module
open scoped TensorProduct
noncomputable section

/-- A whole-label projection lifts to an invertible, marked physical owner
basis, exactly preserving the marked full-target intersection. -/
theorem extend_marked_projection
    {F L U V : Type*} [Field F] [AddCommGroup L] [Module F L]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [FiniteDimensional F L] [FiniteDimensional F U]
    (Y : L →ₗ[F] V) (Q : U →ₗ[F] V) (W : Submodule F L)
    (φ : W →ₗ[F] U) (hY : Function.Surjective Y) (hQ : Function.Surjective Q)
    (hDim : finrank F L = finrank F U)
    (hW : Function.Injective (Y.comp W.subtype))
    (hφ : Q.comp φ = Y.comp W.subtype) :
    ∃ Ψ : L ≃ₗ[F] U, Q.comp Ψ.toLinearMap = Y ∧ Ψ.toLinearMap.comp W.subtype = φ := by
  obtain ⟨s,hs⟩ := Y.exists_rightInverse_of_surjective (range_eq_top.mpr hY)
  obtain ⟨t,ht⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.mpr hQ)
  obtain ⟨l,hl⟩ := (Y.comp W.subtype).exists_leftInverse_of_injective (ker_eq_bot.mpr hW)
  have hs' (v : V) : Y (s v)=v := by
    simpa only [comp_apply, id_apply] using DFunLike.congr_fun hs v
  have ht' (v : V) : Q (t v)=v := by
    simpa only [comp_apply, id_apply] using DFunLike.congr_fun ht v
  have hl' (w : W) : l (Y w)=w := by
    simpa only [comp_apply, id_apply,subtype_apply] using DFunLike.congr_fun hl w
  have hd : finrank F (ker Y)=finrank F (ker Q) := by
    have hy := Y.finrank_range_add_finrank_ker
    have hq := Q.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hY,finrank_top] at hy
    rw [range_eq_top.mpr hQ,finrank_top] at hq
    omega
  let e : ker Y ≃ₗ[F] ker Q := LinearEquiv.ofFinrankEq _ _ hd
  let k : L →ₗ[F] ker Y :=
    (LinearMap.id-s.comp Y).codRestrict _ (fun x => by
      change Y (x-s (Y x))=0
      rw [map_sub,hs',sub_self])
  let j : L →ₗ[F] U := (ker Q).subtype.comp (e.toLinearMap.comp k) + t.comp Y
  have hj (x : L) : Q (j x)=Y x := by
    change Q ((e (k x) : U)+t (Y x))=Y x
    rw [map_add,ht']
    simp [LinearMap.mem_ker.mp (e (k x)).property]
  let d : W →ₗ[F] ker Q :=
    (φ-j.comp W.subtype).codRestrict _ (fun w => by
      change Q (φ w-j w)=0
      rw [map_sub,hj]
      have hz := DFunLike.congr_fun hφ w
      simpa only [comp_apply,subtype_apply,sub_eq_zero] using hz)
  let f : L →ₗ[F] U := j + (ker Q).subtype.comp (d.comp (l.comp Y))
  have hf (x : L) : Q (f x)=Y x := by
    change Q (j x + (d (l (Y x)) : U))=Y x
    rw [map_add,hj,LinearMap.mem_ker.mp (d (l (Y x))).property,add_zero]
  have hw (w : W) : f w=φ w := by
    change j w + (d (l (Y w)):U)=φ w
    rw [hl']
    change j w+(φ w-j w)=φ w
    abel
  have fker (x : ker Y) : f (x:L)=(e x:U) := by
    have hx : Y (x:L)=0 := x.property
    change j (x:L) + (d (l (Y (x:L))) : U)=(e x:U)
    rw [hx,map_zero,map_zero]
    change j (x:L)+0=(e x:U)
    rw [add_zero]
    change ((e (k x)):U)+t (Y (x:L))=(e x:U)
    have hk : k x=x := by
      apply Subtype.ext
      change (x:L)-s (Y (x:L))=x
      rw [hx,map_zero,sub_zero]
    rw [hk,hx,map_zero,add_zero]
  have hfInj : Function.Injective f := by
    apply (ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hfx := LinearMap.mem_ker.mp hx
    have hyx : Y x=0 := by rw [←hf x,hfx,map_zero]
    let y : ker Y := ⟨x,hyx⟩
    have he : (e y:U)=0 := by rw [←fker y]; exact hfx
    have he' : e y = 0 := Subtype.ext he
    have hy' : y=0 := e.injective (by simpa only [map_zero] using he')
    have h := congrArg Subtype.val hy'
    simpa [y,Submodule.mem_bot] using h
  let Ψ : L ≃ₗ[F] U :=
    LinearEquiv.ofBijective f ⟨hfInj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hfInj⟩
  exact ⟨Ψ,LinearMap.ext hf,LinearMap.ext hw⟩

/-- Exceptional coordinates alone can supply the deficit of a genuine
prescribed core map. Its entire restriction on the core is unchanged. -/
theorem complete_deficient_core
    {F C V : Type*} [Field F] [AddCommGroup C] [Module F C]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Yc : C →ₗ[F] V) {k : ℕ}
    (h : finrank F V ≤ finrank F (range Yc)+k) :
    ∃ Y : C × (Fin k → F) →ₗ[F] V, Function.Surjective Y ∧
      Y.comp (inl F C (Fin k → F)) = Yc := by
  classical
  let A := range Yc
  obtain ⟨B,hB⟩ := A.exists_isCompl
  have hc : finrank F A + finrank F B = finrank F V := Submodule.finrank_add_eq_of_isCompl hB
  have hb : finrank F B≤k := by change finrank F V≤finrank F A+k at h; omega
  let e : B ≃ₗ[F] (Fin (finrank F B) → F) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let trim : (Fin k → F) →ₗ[F] (Fin (finrank F B) → F) :=
    { toFun := fun x i => x (Fin.castLE hb i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htrim : Function.Surjective trim := by
    intro u
    have hi : Function.Injective (Fin.castLE hb) := Fin.castLE_injective hb
    refine ⟨Function.extend (Fin.castLE hb) u (fun _ => 0),?_⟩
    funext i
    change Function.extend (Fin.castLE hb) u (fun _ => 0) (Fin.castLE hb i) = u i
    exact hi.extend_apply u _ i
  let bmap : (Fin k → F) →ₗ[F] B := e.symm.toLinearMap.comp trim
  have hbm : Function.Surjective bmap := e.symm.surjective.comp htrim
  let Y := Yc.coprod (B.subtype.comp bmap)
  refine ⟨Y,?_,?_⟩
  · intro v
    obtain ⟨⟨a,b⟩,hv⟩ := (A.prodEquivOfIsCompl B hB).surjective v
    obtain ⟨x,hx⟩ : ∃ x, Yc x = a.val := a.property
    obtain ⟨y,hy⟩ := hbm b
    refine ⟨(x,y),?_⟩
    change Yc x + (bmap y : V)=v
    rw [hx,hy]
    exact hv
  · ext x
    change Yc x + (bmap 0 : V)=Yc x
    rw [map_zero]
    exact add_zero _

/-- The actual receiver endpoint is a tensor exactness assertion.
Only the primary rows modulo the actual background core need to span. -/
theorem tensor_span_of_projected_primary
    {F V T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup T] [Module F T] (B : Submodule F V)
    (H : Submodule F (V ⊗[F] T))
    (h : H.map (B.mkQ.rTensor T) = ⊤) :
    H ⊔ range (B.subtype.rTensor T) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (B.mkQ.rTensor T) x ∈ H.map (B.mkQ.rTensor T) := by rw [h]; exact trivial
  obtain ⟨y,hy,he⟩ := hx
  have hr : x-y ∈ range (B.subtype.rTensor T) := by
    rw [← rTensor_mkQ]
    show (B.mkQ.rTensor T) (x-y)=0
    rw [map_sub,he,sub_self]
  apply Submodule.mem_sup.mpr
  exact ⟨y,hy,x-y,hr,by abel⟩

/-- The thin quotient is filled independently at actual primary third
basis vectors; no hypothetical tensor directions or slot counts appear. -/
theorem tensor_span_of_marked_primary_basis
    {F V T I : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup T] [Module F T] [Fintype I] (B : Submodule F V)
    (H : Submodule F (V ⊗[F] T)) (z : Basis I F T)
    (A : I → Submodule F V)
    (onto : ∀ i, (A i).map B.mkQ = ⊤)
    (rows : ∀ i (v : V), v ∈ A i → v ⊗ₜ[F] z i ∈ H) :
    H ⊔ range (B.subtype.rTensor T) = ⊤ := by
  classical
  apply tensor_span_of_projected_primary
  apply eq_top_iff.mpr
  rw [← TensorProduct.span_tmul_eq_top F (V ⧸ B) T]
  apply span_le.mpr
  rintro _ ⟨v,t,rfl⟩
  rw [← z.sum_repr t,TensorProduct.tmul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [TensorProduct.tmul_smul]
  apply Submodule.smul_mem
  have hv : v ∈ (A i).map B.mkQ := by rw [onto i]; exact trivial
  obtain ⟨v',hv',he⟩ := hv
  exact ⟨v' ⊗ₜ[F] z i,rows i v' hv',by rw [rTensor_tmul,he]⟩

#print axioms extend_marked_projection
#print axioms complete_deficient_core
#print axioms tensor_span_of_projected_primary
#print axioms tensor_span_of_marked_primary_basis
end
end RectangularH3.SmallWide.Deficient152
