import CoreFanMotionGaleMax351

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 1000000 in
theorem maximal_literal_word_support559 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H] (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank=(literalJac293 m).rank →
      literalJac293 n *ᵥ g=0 → (slices293 g).rank≤T.rank)
    (hS : IsUnit ((literalThird343 s m).submatrix _root_.id Sum.inr).det)
    {D : H ⊕ Fin c → Type*} [∀ i, Fintype (D i)]
    (bas : (i : H ⊕ Fin c) → Basis (D i) ℂ (seedPairSpace343 m (s i)))
    (f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)
    (hf : pairValues (fun i j => (bas i j).val) f=T*literalThird343 s m) :
    let B := fun i j => (bas i j).val
    let Γ := normalizedSeedGale341 (literalThird343 s m)
    Support131 B f = range T.mulVecLin ∧
    ∀ (Λ : Matrix H (H ⊕ Fin c) ℂ) (f' : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ),
      Λ.rank=Fintype.card H → (fixedPairGale B Λ).rank=(fixedPairGale B Γ).rank →
      fixedPairGale B Λ*f'=0 → (pairValues B f').rank≤(pairValues B f).rank := by
  classical
  dsimp only
  let Z := literalThird343 s m
  let B := fun i j => (bas i j).val
  let Γ := normalizedSeedGale341 Z
  have hZ : Z.rank=c := by
    have hl := (rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hS)).ge.trans
      (Matrix.rank_submatrix_le Z _root_.id Sum.inr)
    exact (by simpa using Matrix.rank_le_card_height Z : Z.rank≤c).antisymm
      (by simpa using hl)
  have hZtop : range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Z.rank = finrank ℂ (Fin c → ℂ)
    rw [hZ, Module.finrank_pi,Fintype.card_fin]
  have hP : Support131 B f = range T.mulVecLin := by
    change range (pairValues B f).mulVecLin = _
    rw [hf, Matrix.mulVecLin_mul, LinearMap.range_comp,hZtop,Submodule.map_top]
  refine ⟨hP,?_⟩
  intro Λ f' hΛ hEqual hf'
  obtain ⟨n,hx,hy,hZn,hK⟩ := full_gale_lifts_actual_marks348 s m Λ hΛ
  let n' : Mark293 a b c r := ⟨m.x,m.y,n.z⟩
  have heq : n=n' := by
    cases n
    simpa [n'] using And.intro hx hy
  have hZn' : (literalThird343 s n').rank=c := heq ▸ hZn
  have hK' : ker (literalThird343 s n').mulVecLin=galeRelation Λ := heq ▸ hK
  have hg := fixed_gale_nullity_eq_literal350 s m Γ hZ
    (normalized_seed_gale_relation346 Z hS).symm bas
  have hn := fixed_gale_nullity_eq_literal350 s n' Λ hZn' hK' bas
  have hRand (N : Matrix H (H ⊕ Fin c) ℂ) :
      (fixedPairGale B N).rank + finrank ℂ (ker (fixedPairGale B N).mulVecLin) =
        finrank ℂ (((i : H ⊕ Fin c) × D i) → ℂ) :=
    (fixedPairGale B N).mulVecLin.finrank_range_add_finrank_ker
  have hE : (literalJac293 n').rank=(literalJac293 m).rank := by
    change (fixedPairGale B Λ).rank=(fixedPairGale B Γ).rank at hEqual
    change finrank ℂ (ker (fixedPairGale B Λ).mulVecLin)=_ at hn
    change finrank ℂ (ker (fixedPairGale B Γ).mulVecLin)=_ at hg
    have hn' := hRand Λ
    have hg' := hRand Γ
    rw [hn,hEqual] at hn'
    rw [hg] at hg'
    have hnJ := (literalJac293 n').mulVecLin.finrank_range_add_finrank_ker
    have hgJ := (literalJac293 m).mulVecLin.finrank_range_add_finrank_ker
    change (literalJac293 n').rank + _ = _ at hnJ
    change (literalJac293 m).rank + _ = _ at hgJ
    omega
  obtain ⟨T',hRead,hCon⟩ := any_gale_word_descends_actual349 s n' Λ hZn' hK' B
    (fun i j => (bas i j).property) f' hf'
  have hR : (pairValues B f).rank=T.rank := by
    change finrank ℂ (Support131 B f)=finrank ℂ (range T.mulVecLin)
    rw [hP]
  calc
    (pairValues B f').rank ≤ T'.rank := by rw [← hRead]; exact Matrix.rank_mul_le_left _ _
    _ ≤ T.rank := hSupp n' (fun q => T' q.1 q.2) hE hCon
    _ = (pairValues B f).rank := hR.symm

#print axioms maximal_literal_word_support559
end
end RectangularH3.FortyEight.SmallWide
