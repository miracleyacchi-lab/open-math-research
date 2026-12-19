import CoreFanMotionGaleDescend349

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

theorem full_literal_word_support551 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H] (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (hT : T.rank=c)
    (hZ : (literalThird343 s m).rank=c)
    {D : H ⊕ Fin c → Type*} [∀ i, Fintype (D i)]
    (B : (i : H ⊕ Fin c) → D i → Fin a × Fin b → ℂ)
    (hB : ∀ i j, B i j ∈ seedPairSpace343 m (s i))
    (f : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ)
    (hf : pairValues B f=T*literalThird343 s m) :
    Support131 B f = range T.mulVecLin ∧
    ∀ (Λ : Matrix H (H ⊕ Fin c) ℂ) (f' : Matrix ((i : H ⊕ Fin c) × D i) Unit ℂ),
      Λ.rank=Fintype.card H → fixedPairGale B Λ*f'=0 →
      (pairValues B f').rank ≤ (pairValues B f).rank := by
  let Z := literalThird343 s m
  have hZtop : range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change (literalThird343 s m).rank = finrank ℂ (Fin c → ℂ)
    rw [hZ, Module.finrank_pi,Fintype.card_fin]
  have hP : Support131 B f = range T.mulVecLin := by
    change range (pairValues B f).mulVecLin = _
    rw [hf, Matrix.mulVecLin_mul, LinearMap.range_comp,hZtop,Submodule.map_top]
  refine ⟨hP,?_⟩
  intro Λ f' hΛ hf'
  obtain ⟨n,hx,hy,hn,hK⟩ := full_gale_lifts_actual_marks348 s m Λ hΛ
  have hBn (i j) : B i j∈seedPairSpace343 n (s i) := by
    unfold seedPairSpace343 at *
    rw [hx,hy]
    exact hB i j
  obtain ⟨T',hRead,_⟩ := any_gale_word_descends_actual349 s n Λ hn hK B hBn f' hf'
  have hc : (pairValues B f).rank=c := by
    change finrank ℂ (Support131 B f)=c
    rw [hP]
    exact hT
  rw [← hRead,hc]
  exact (Matrix.rank_mul_le_right _ _).trans (by rw [hn])

#print axioms full_literal_word_support551
end
end RectangularH3.FortyEight.SmallWide
