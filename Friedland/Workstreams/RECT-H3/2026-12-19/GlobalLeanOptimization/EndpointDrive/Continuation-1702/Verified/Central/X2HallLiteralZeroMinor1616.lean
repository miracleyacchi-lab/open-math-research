import X2NearPivot0922
import X2NativeRadoConsume0245
import X2H0Card0134

namespace RectangularH3.X2
open Module MvPolynomial
variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem range_sum_elim1616 {U V Z : Type*} (f : U→Z) (g : V→Z) :
    Set.range (Sum.elim f g) = Set.range f ∪ Set.range g := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    cases l with
    | inl l => exact Or.inl ⟨l,rfl⟩
    | inr l => exact Or.inr ⟨l,rfl⟩
  · rintro (⟨l,rfl⟩|⟨l,rfl⟩)
    · exact ⟨Sum.inl l,rfl⟩
    · exact ⟨Sum.inr l,rfl⟩

/-- Actual zero-specialized ordinary-plus-core matrix: once the
polynomial readback agrees with the literal Hall labels at zero, the
same original columns supply the determinant used by the ordered
physical restoration. This does not assert the off-zero readback. -/
theorem hall_literal_zero_minor1616
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (i j : G)
    (b : Finset (rawBasic0134 (B:=B))) (s : Finset (Sigma (fun u=>Q u⊕T u)))
    (d : MvPolynomial (Fin 3) K)
    (R : Matrix (I×J) (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕ (b⊕s))
      (MvPolynomial (Fin 3) K))
    (hd : eval 0 d≠0) :
    let Bc := fun l : b => ordinary0134 (A.donor l.val.1) (.inl l.val.2)
    let Ec := fun l : s => ordinary0134 (A.donor l.val.1) (.inr l.val.2)
    (∀ c, ∃ s₀ : K, s₀ ≠ 0 ∧
      (R.map (eval 0)).col c = s₀ • Sum.elim (A.core i j) (Sum.elim Bc Ec) c) →
    (Submodule.span K (Set.range (A.core i j)) ⊔ Submodule.span K (Set.range Bc)) ⊔
      Submodule.span K (Set.range Ec) = ⊤ →
    ∃ pick : (I×J) ↪ (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕ (b⊕s)),
      eval 0 (d * (R.submatrix id pick).det)≠0 := by
  classical
  intro Bc Ec hCol hSpan
  let A0 := R.map (eval 0)
  let v := Sum.elim (A.core i j) (Sum.elim Bc Ec)
  have hScaled : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range A0.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    obtain ⟨s₀,hs₀,hc⟩ := hCol c
    have hs : A0.col c ∈ Submodule.span K (Set.range A0.col) :=
      Submodule.subset_span ⟨c,rfl⟩
    have hv := (Submodule.span K (Set.range A0.col)).smul_mem s₀⁻¹ hs
    change A0.col c = s₀ • v c at hc
    rwa [hc,smul_smul,inv_mul_cancel₀ hs₀,one_smul] at hv
  have hTop : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (Sum.elim (A.core i j) (Sum.elim Bc Ec))) = ⊤
    rw [range_sum_elim1616 (A.core i j) (Sum.elim Bc Ec),
      range_sum_elim1616 Bc Ec,Submodule.span_union,Submodule.span_union,←sup_assoc]
    exact hSpan
  have hC : Submodule.span K (Set.range A0.col) = ⊤ := top_unique (hTop ▸ hScaled)
  have hR : A0.transpose.rank = finrank K (I×J→K) := by
    rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,hC,finrank_top]
  have hK := LinearMap.finrank_range_add_finrank_ker A0.transpose.mulVecLin
  change A0.transpose.rank + finrank K (LinearMap.ker A0.transpose.mulVecLin) =
    finrank K (I×J→K) at hK
  have hZ : finrank K (LinearMap.ker A0.transpose.mulVecLin) = 0 := by omega
  have hi : Function.Injective A0.transpose.mulVecLin :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hZ)
  obtain ⟨p,hp⟩ := near_minor_pivot_of_kernel0922 R hi
  exact ⟨p,by rw [map_mul]; exact mul_ne_zero hd hp⟩

#print axioms hall_literal_zero_minor1616
end RectangularH3.X2
