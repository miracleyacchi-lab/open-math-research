import CoreFanPinnedFixedFrame584
import CoreFanHigherGramAlignment565
import CoreFanFullStationaryAssembly362

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

def pairFrameAction585 {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin a × Fin b → ℂ) :=
  (Matrix.of fun (p q : Fin a × Fin b) => A p.1 q.1 * B p.2 q.2).mulVecLin

theorem pair_frame_rank_one585 {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    pairFrameAction585 A B (fun p => x p.1*y p.2) =
      fun p => (A *ᵥ x) p.1 * (B *ᵥ y) p.2 := by
  funext ⟨i,j⟩
  simp only [pairFrameAction585,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem pair_frame_tangent585 {a b c r : ℕ}
    (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (m n : Mark293 a b c r) (i : Fin r)
    (hx : n.x i=A *ᵥ m.x i) (hy : n.y i=B *ᵥ m.y i)
    (v : PairArm300 a b → ℂ) :
    pairFrameAction585 A B (literalPairMatrix362 m i *ᵥ v)=
      literalPairMatrix362 n i *ᵥ Sum.elim (A *ᵥ (v ∘ Sum.inl)) (B *ᵥ (v ∘ Sum.inr)) := by
  have he : literalPairMatrix362 m i *ᵥ v =
      (fun p => (v ∘ Sum.inl) p.1*m.y i p.2)+(fun p => m.x i p.1*(v ∘ Sum.inr) p.2) := by
    funext p
    exact literal_pair_read362 m i v p
  rw [he,map_add,pair_frame_rank_one585,pair_frame_rank_one585]
  funext p
  rw [literal_pair_read362,hx,hy]
  rfl

theorem pinned_frame_pair_arms585 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (i : Fin r) :
    let m := literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl)
    let n := literalMarkOf294 (higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A B z) ∘ Sum.inl)
    n.x i=(A.submatrix e₁ e₁) *ᵥ m.x i ∧ n.y i=(B.submatrix e₂ e₂) *ᵥ m.y i := by
  dsimp only
  have hm := higher_gram_extension_exact565 e₁ e₂ t z
  have hn := higher_gram_extension_exact565 e₁ e₂ t (pinnedFrameAction584 A B z)
  constructor
  · have hM := funext (hm.1 i)
    rw [hM, Matrix.submatrix_mulVec_equiv]
    funext j
    rw [hn.1 i j]
    change (A *ᵥ (fun l => z (.inl (.inl (i,l))))) (e₁ j)=_
    have he : (fun j => z (.inl (.inl (i,e₁ j)))) ∘ e₁.symm = fun l => z (.inl (.inl (i,l))) := by
      funext l; simp
    rw [he]
    rfl
  · have hM := funext (hm.2.1 i)
    rw [hM,Matrix.submatrix_mulVec_equiv]
    funext j
    rw [hn.2.1 i j]
    change (B *ᵥ (fun l => z (.inl (.inr (i,l))))) (e₂ j)=_
    have he : (fun j => z (.inl (.inr (i,e₂ j)))) ∘ e₂.symm = fun l => z (.inl (.inr (i,l))) := by
      funext l; simp
    rw [he]
    rfl

/-- A covector of the genuine transformed pair pulls back to one killing
the exact normalized physical pair domain at that same label. -/
theorem pinned_frame_pullback_pair585 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (i : Fin r)
    (L : Module.Dual ℂ (Fin a × Fin b → ℂ)) :
    let m := literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl)
    let n := literalMarkOf294 (higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A B z) ∘ Sum.inl)
    L∈(range (literalPairMatrix362 n i).mulVecLin).dualAnnihilator →
      L.comp (pairFrameAction585 (A.submatrix e₁ e₁) (B.submatrix e₂ e₂)) ∈
        (range (literalPairMatrix362 m i).mulVecLin).dualAnnihilator := by
  dsimp only
  intro h
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro v ⟨u,rfl⟩
  obtain ⟨hX,hY⟩ := pinned_frame_pair_arms585 e₁ e₂ A B t z i
  rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,pair_frame_tangent585 _ _ _ _ i hX hY]
  exact (Submodule.mem_dualAnnihilator _).mp h _ (LinearMap.mem_range_self _ _)

#print axioms pinned_frame_pullback_pair585
end
end RectangularH3.FortyEight.SmallWide
