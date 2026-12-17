import ActualPureLeaf146

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

/-- The third arms of the literal Jacobian make every support form
annihilate the actual independent marked radials. -/
theorem actualSupportRadialBound147 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (hT : IsConormal133 z T)
    (hR : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))) :
    (supportMatrix144 T).rank + r ≤ a*b := by
  let F := (supportMatrix144 T)ᵀ
  let E : PairSpace a b ≃ₗ[ℂ] (Fin a × Fin b → ℂ) :=
    { toFun := fun v (i,j) => v j i
      invFun := fun v j i => v (i,j)
      left_inv := fun _ => rfl
      right_inv := fun v => funext (fun ⟨i,j⟩ => rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let R (i : Fin r) := E (radial (xAt z i) (yAt z i))
  have hi : LinearIndependent ℂ R := hR.map' E.toLinearMap
    (LinearMap.ker_eq_bot.mpr E.injective)
  have hk (i : Fin r) : R i ∈ LinearMap.ker F.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext k
    have he := congrFun hT (i,.inr (.inr k))
    change (F *ᵥ R i) k = 0
    simpa [F,R,E,supportMatrix144,rawJac,xAt,yAt,radial,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,apply_ite,ite_mul,mul_comm] using he
  have hl : span ℂ (Set.range R) ≤ LinearMap.ker F.mulVecLin := span_le.mpr <| by
    rintro _ ⟨i,rfl⟩
    exact hk i
  have hh := Submodule.finrank_mono hl
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hh
  have hn := F.mulVecLin.finrank_range_add_finrank_ker
  change F.rank + finrank ℂ (LinearMap.ker F.mulVecLin) = _ at hn
  rw [show F.rank = (supportMatrix144 T).rank from Matrix.rank_transpose _,
    show finrank ℂ (Fin a × Fin b → ℂ) = a*b by simp] at hn
  omega

/-- On the raw a=49 leaf E<c. Thus only the proper support case can
occur; the difficult full-support contact-flag identity is not needed. -/
theorem leafZero_deficit_lt_third147 {b c : ℕ} (h : Strict 49 b c)
    (hb : 858 ≤ b) (hs : deficit 49 b c/L 49 b=3) :
    deficit 49 b c < c := by
  let L₀ := L 49 b
  let E := deficit 49 b c
  let r := expected 49 b c
  have hL : L₀ = b+47 := by unfold L₀ L; omega
  have hs' : E/L₀=3 := hs
  have hmd := Nat.mod_add_div E L₀
  have hms := Nat.mod_lt E (show 0<L₀ by omega)
  have hEu : E<4*L₀ := by rw [hs'] at hmd; omega
  by_contra! hbad
  change c ≤ E at hbad
  have hc : c ≤ 4*L₀ := by omega
  have h0 : 9*b*c ≤ 40*b*L₀ := calc
    _ ≤ 9*b*(4*L₀) := Nat.mul_le_mul_left _ hc
    _ = 36*b*L₀ := by ring
    _ ≤ 40*b*L₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 36≤40))
  have h1 : 49*b*c ≤ (L₀+c)*(40*b) := by
    calc
      _ = 9*b*c+40*b*c := by ring
      _ ≤ 40*b*L₀+40*b*c := Nat.add_le_add_right h0 _
      _ = _ := by ring
  have hr : r ≤ 40*b := by
    unfold r expected
    rw [show 49+b+c-2 = L₀+c by omega]
    exact (ceilDiv_le_iff_le_mul (by omega : 0<L₀+c)).mpr h1
  have hsum : E+r=49*b := by
    have hroom := strict_radial_room132 h
    change 49*b-r+r=49*b
    omega
  omega

theorem leafZero_actual_proper_support147 {b c : ℕ} (h : Strict 49 b c)
    (hb : 858≤b) (hs : deficit 49 b c/L 49 b=3)
    (z : Marks (expected 49 b c) 49 b c → ℂ)
    (T : TensorIndex 49 b c → ℂ) (hT : IsConormal133 z T)
    (hR : LinearIndependent ℂ (fun i => radial (xAt z i) (yAt z i))) :
    (supportMatrix144 T).rank < c := by
  have hh := actualSupportRadialBound147 z T hT hR
  have he : (supportMatrix144 T).rank ≤ deficit 49 b c := by unfold deficit; omega
  exact he.trans_lt (leafZero_deficit_lt_third147 h hb hs)

#print axioms leafZero_actual_proper_support147
end
end RectangularH3.FortyEight.Mixed
