import CoreFanLiteralLowCommon306

/-! Passing to the second projected factor does not increase the
dimension of the raw contact image. The one-dimensional gauge kernel
of the pair tangent is paid for by the first-factor radial direction
in the kernel of the second projection. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

theorem fan_literal_low_dimension310 {a b c r : ℕ}
    (u : Arm293 a b c r → ℂ) (i : Fin r)
    (S : Submodule ℂ (Fin a × Fin b → ℂ))
    (hrad : literalRadial302 u i ∈ S)
    (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 u).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 u).y i y₀ ≠ 0) :
    let F := ((pairPoly300 i).map (eval u)).mulVecLin
    let G := ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval u)).mulVecLin
    finrank ℂ ((S.comap F).map G) ≤ finrank ℂ ↥(S ⊓ range F) := by
  classical
  let F := ((pairPoly300 i).map (eval u)).mulVecLin
  let G := ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval u)).mulVecLin
  let X := S.comap F
  let F' := F.domRestrict X
  let G' := G.domRestrict X
  change finrank ℂ (X.map G) ≤ finrank ℂ ↥(S ⊓ range F)
  have hrF : range F' = S ⊓ range F := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.property,⟨v.val,rfl⟩⟩
    · rintro ⟨hw,v,rfl⟩
      exact ⟨⟨v,hw⟩,rfl⟩
  have hrG : range G' = X.map G := LinearMap.range_domRestrict X G
  have hFzero (w : PairArm300 a b → ℂ) (hw : F w = 0) (hcoord : w (.inl x₀) = 0) :
      w = 0 := by
    have hEq (j : Fin a) (k : Fin b) :
        w (.inl j) * (literalMarkOf294 u).y i k +
          (literalMarkOf294 u).x i j * w (.inr k) = 0 := by
      rw [← pair_tangent_eval300 i u w (j,k)]
      exact congrFun hw (j,k)
    have hy' (k : Fin b) : w (.inr k) = 0 := by
      have H := hEq x₀ k
      rw [hcoord,zero_mul,zero_add] at H
      exact (mul_eq_zero.mp H).resolve_left hx
    funext z
    rcases z with j | k
    · have H := hEq j y₀
      rw [hy',mul_zero,add_zero] at H
      exact (mul_eq_zero.mp H).resolve_right hy
    · exact hy' k
  let pick : ker F' →ₗ[ℂ] ℂ := (LinearMap.proj (.inl x₀)).comp
    (X.subtype.comp (ker F').subtype)
  have hai : Function.Injective pick := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hFzero
    · have hv := LinearMap.mem_ker.mp v.property
      have hw := LinearMap.mem_ker.mp w.property
      change F v.val.val = 0 at hv
      change F w.val.val = 0 at hw
      rw [map_sub,hv,hw,sub_self]
    · exact sub_eq_zero.mpr h
  have hFdim : finrank ℂ (ker F') ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f:=pick) hai
  let w : PairArm300 a b → ℂ := Sum.elim ((literalMarkOf294 u).x i) 0
  have hwX : w ∈ X := by
    change F w ∈ S
    have he : F w = literalRadial302 u i := by
      funext j
      change ((pairPoly300 i).map (eval u) *ᵥ w) j = _
      rw [pair_tangent_eval300]
      simp [w,literalRadial302]
    rwa [he]
  have hwG : G' ⟨w,hwX⟩ = 0 := by
    funext j
    exact pair_second_eval301 u w j
  have hwK : (⟨w,hwX⟩ : X) ∈ ker G' := mem_ker.mpr hwG
  have hwne : (⟨w,hwX⟩ : X) ≠ 0 := by
    intro hz
    exact hx (congrArg (fun v : X => v.val (.inl x₀)) hz)
  have hKG : 1 ≤ finrank ℂ (ker G') :=
    Submodule.one_le_finrank_iff.mpr (fun hz => by
      rw [hz] at hwK
      exact hwne (by simpa using hwK))
  have h₁ := F'.finrank_range_add_finrank_ker
  have h₂ := G'.finrank_range_add_finrank_ker
  rw [hrF] at h₁
  rw [hrG] at h₂
  omega

#print axioms fan_literal_low_dimension310
end
end RectangularH3.FortyEight.SmallWide
