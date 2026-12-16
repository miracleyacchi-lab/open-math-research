import LimitStripsG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
open MvPolynomial
variable {a b c r : ℕ}

theorem crossed_mul {E : Type*} [Fintype E] (i k : Fin a)
    (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ) (α β : ℂ) (Y Z : E → ℂ)
    (p : TiltPar a b c → ℂ) (u : Diff i k → ℂ) :
    ((crossed i k Hy Hz α β Y Z).map (eval p)).mulVec u =
      (α * Hy (∑ j, u j • dd (tiltU p) i j.val k)) • Y +
      (β * Hz (∑ j, u j • dd (tiltV p) i j.val k)) • Z := by
  classical
  funext l
  change (∑ j : Diff i k, eval p (crossed i k Hy Hz α β Y Z l j) * u j) = _
  simp only [crossed_eval,add_mul,Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    map_sum,map_smul,Finset.mul_sum,Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem coeff_extract {I : Type*} [Fintype I] [DecidableEq I] (y : I → Vec b) (H : Vec b →ₗ[ℂ] ℂ)
    (s : I) (h : ∀ j, H (y j) = if j=s then 1 else 0) (A : I → ℂ) :
    H (∑ j, A j • y j) = A s := by
  classical
  simp [map_sum,map_smul,h,mul_ite]

/-- A full actual pair block produces a real η-deformed tangent residual,
escaping the low derivative span in the physical old-strip quotient. -/
theorem pair_to_eta (e : Fin r → Bool → Fin a) (R : Fin r → Option (Fin a))
    (p : Par a b c r → ℂ) (h : ∀ t, e t false ≠ e t true) (i k l m j : Fin a) (hk : k ≠ i)
    (s₀ : Inc r e i) (hj : e s₀.val.1 (!s₀.val.2)=j) (hl : j ≠ l)
    (hR : R s₀.val.1=some l) (hrest : ∀ s : Inc r e i, s ≠ s₀ → R s.val.1=none)
    (hyH : LinearIndependent ℂ (fun s : Inc r e i => yOld p s.val.1))
    (hzH : LinearIndependent ℂ (fun s : Inc r e i => zOld p s.val.1))
    (hyL : LinearIndependent ℂ (fun s : Inc r e l => yOld p s.val.1))
    (hzL : LinearIndependent ℂ (fun s : Inc r e l => zOld p s.val.1))
    (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ)
    (cY : ∀ s : Inc r e i, Hy (yOld p s.val.1) = if s=s₀ then 1 else 0)
    (cZ : ∀ s : Inc r e i, Hz (zOld p s.val.1) = if s=s₀ then 1 else 0)
    (hK : Fintype.card (Resid b c (Inc r e l) (Inc r e l)) = Fintype.card (Diff l m)+1)
    (hblock : let α := (slope j-slope l)/(slope j-slope i)
      let H := hardMatrix (fun s : Inc r e i => yOld p s.val.1)
        (fun s : Inc r e i => zOld p s.val.1) hyH hzH i k
      let L := hardMatrix (fun s : Inc r e l => yOld p s.val.1)
        (fun s : Inc r e l => zOld p s.val.1) hyL hzL l m
      let Q := crossed i k Hy Hz α α
        (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim (qmap _ hyL (yOld p s₀.val.1)) 0)
        (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim 0 (qmap _ hzL (zOld p s₀.val.1)))
      Function.Surjective ((Matrix.fromBlocks H 0 Q L).map (eval (freezeTilt p))).mulVec) :
    ∃ U V, support l (strip U V) ∈ LEta e R p ∧
      Sum.elim (qmap _ hyL U) (qmap _ hzL V) ∉
      LinearMap.range (((hardMatrix (fun s : Inc r e l => yOld p s.val.1)
        (fun s : Inc r e l => zOld p s.val.1) hyL hzL l m).map (eval (freezeTilt p))).mulVecLin) := by
  classical
  let α := (slope j-slope l)/(slope j-slope i)
  let yH := fun s : Inc r e i => yOld p s.val.1
  let zH := fun s : Inc r e i => zOld p s.val.1
  let yL := fun s : Inc r e l => yOld p s.val.1
  let zL := fun s : Inc r e l => zOld p s.val.1
  let H := hardMatrix yH zH hyH hzH i k
  let L := hardMatrix yL zL hyL hzL l m
  let Q := crossed i k Hy Hz α α
        (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim (qmap _ hyL (yOld p s₀.val.1)) 0)
        (fun (f : Resid b c (Inc r e l) (Inc r e l)) => f.elim 0 (qmap _ hzL (zOld p s₀.val.1)))
  let φ := eval (freezeTilt p)
  have hb : Function.Surjective (Matrix.fromBlocks (H.map φ) 0 (Q.map φ) (L.map φ)).mulVec := by
    have he : (Matrix.fromBlocks H 0 Q L).map φ =
        Matrix.fromBlocks (H.map φ) 0 (Q.map φ) (L.map φ) := by
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.map_apply]
    rw [← he]
    exact hblock
  obtain ⟨u,hu,hcross⟩ := pair_residue _ _ _ hb hK
  have hU : (∑ j : Diff i k, u j • dd (yNew p) i j.val k) ∈ oldSpace yH := by
    apply (qmap_zero_iff yH hyH _).1
    funext t
    have hh := congrFun hu (.inl t)
    rw [show H.map φ = _ from rfl,differences_mulVec] at hh
    exact hh
  have hV : (∑ j : Diff i k, u j • dd (zNew p) i j.val k) ∈ oldSpace zH := by
    apply (qmap_zero_iff zH hzH _).1
    funext t
    have hh := congrFun hu (.inr t)
    rw [show H.map φ = _ from rfl,differences_mulVec] at hh
    exact hh
  rw [oldSpace,Submodule.mem_span_range_iff_exists_fun] at hU hV
  obtain ⟨A,hA⟩ := hU
  obtain ⟨B,hB⟩ := hV
  let U := (A s₀*α) • yOld p s₀.val.1
  let V := (B s₀*α) • zOld p s₀.val.1
  refine ⟨U,V,?_,?_⟩
  · apply Packet.constant_mem
    intro η hη
    have hh := (qEta e R η p).smul_mem η⁻¹
      (donor_single_eta e R p h i k l j hk s₀ hj hl hR hrest u A B hA.symm hB.symm η)
    have hx : support l (strip U V) ∈ qEta e R η p := by
      simpa only [inv_smul_smul₀ hη] using hh
    exact (flat_mem _).2 hx
  · have he : (Q.map φ).mulVec u = Sum.elim (qmap yL hyL U) (qmap zL hzL V) := by
      change ((crossed i k Hy Hz α α _ _).map (eval (freezeTilt p))).mulVec u = _
      rw [crossed_mul]
      have hU : tiltU (freezeTilt p) = yNew p := rfl
      have hV : tiltV (freezeTilt p) = zNew p := rfl
      rw [hU,hV,← hA,← hB,coeff_extract yH Hy s₀ cY,coeff_extract zH Hz s₀ cZ]
      funext f
      cases f <;> simp [U,V,yL,zL,map_smul,mul_comm]
    rwa [he] at hcross

#print axioms pair_to_eta
end
end RectangularH3.G59
