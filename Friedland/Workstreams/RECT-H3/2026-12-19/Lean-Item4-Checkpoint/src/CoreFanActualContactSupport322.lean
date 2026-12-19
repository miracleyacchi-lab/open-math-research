import CoreFanContactExtended308
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module

theorem fan_actual_contact_support322 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ
      (fun i => eval x (f i)) = 0) :
    extendedContact308 e f x ≤ ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin := by
  let u := x ∘ e
  let g := fun i => eval x (f i)
  let F : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun i => C (g i)
  let G := (slices293 g).transpose
  change actualContactSum302 F u ≤ ker G.mulVecLin
  unfold actualContactSum302
  apply sup_le
  · apply iSup_le
    intro i
    rintro _ ⟨v,hv,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hv' : (literalBorder300 i F).map (eval u) *ᵥ v = 0 := hv
    have hc : (contactTests300 i F).map (eval u) = G * (pairPoly300 i).map (eval u) := by
      rw [contactTests300,Matrix.map_mul]
      congr 1
      ext j p
      simp [G,slices293,F]
    have hi : (contactImagePoly300 i).map (eval u) *ᵥ v =
        (pairPoly300 i).map (eval u) *ᵥ (v ∘ Sum.inl) := by
      funext p
      rw [contact_image_eval300,pair_tangent_eval300]
      rfl
    change G *ᵥ ((contactImagePoly300 i).map (eval u) *ᵥ v) = 0
    rw [hi,Matrix.mulVec_mulVec,← hc]
    funext j
    have hz := congrFun hv' (.inl j)
    rw [literal_border_eval300,Matrix.fromBlocks_mulVec] at hz
    simpa using hz
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    have hrow := congrFun hf (i,.inr (.inr j))
    change (∑ p, G j p * literalRadial302 u i p) = 0
    classical
    simpa [G,g,u,slices293,literalJac293,literalRadial302,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,ite_mul,mul_comm,mul_left_comm,mul_assoc] using hrow

theorem fan_actual_support_rank_le_flag322 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ
      (fun i => eval x (f i)) = 0) :
    (slices293 (fun i => eval x (f i))).rank ≤
      finrank ℂ (extendedContact308 e f x).dualAnnihilator := by
  let S := extendedContact308 e f x
  let G := (slices293 (fun i => eval x (f i))).transpose
  have hS : S ≤ ker G.mulVecLin := fan_actual_contact_support322 e f x hf
  have hd := Submodule.finrank_mono hS
  have hG := G.mulVecLin.finrank_range_add_finrank_ker
  have hZ := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  change (G.transpose).rank ≤ finrank ℂ S.dualAnnihilator
  rw [Matrix.rank_transpose]
  change finrank ℂ (range G.mulVecLin) ≤ finrank ℂ S.dualAnnihilator
  omega

#print axioms fan_actual_support_rank_le_flag322
#print axioms fan_actual_contact_support322
end RectangularH3.FortyEight.SmallWide
