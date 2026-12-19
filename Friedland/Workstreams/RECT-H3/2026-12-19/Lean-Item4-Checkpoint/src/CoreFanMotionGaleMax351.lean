import CoreFanMotionGaleNullity350
import CoreFanMotionSeedQuotient346

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

theorem seed_pair_only_xy351 {a b c r : ℕ} (m n : Mark293 a b c r)
    (hx : n.x=m.x) (hy : n.y=m.y) (i : Fin r) :
    seedPairSpace343 n i = seedPairSpace343 m i := by
  unfold seedPairSpace343
  rw [hx,hy]

private theorem rank_order_transfer351 (rG rM rJ rN kJ kN dG dJ : ℕ)
    (hG : rG + kJ = dG) (hM : rM + kN = dG)
    (hJ : rJ + kJ = dJ) (hN : rN + kN = dJ) (h : rN ≤ rJ) :
    rM ≤ rG := by omega

set_option maxHeartbeats 1000000 in
/-- At a maximal literal Jacobian, the normalized Gale operator also has
maximum rank over **all** full-row-rank competitors on the fixed pairs.
The rank premise for the rational physical arc is not assumed separately. -/
theorem literal_max_implies_gale_max351 {a b c r : ℕ} {H : Type*}
    [Fintype H] [DecidableEq H]
    (s : H ⊕ Fin c ≃ Fin r) (m : Mark293 a b c r)
    (hMax : ∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank)
    (hS : IsUnit ((literalThird343 s m).submatrix _root_.id Sum.inr).det)
    {D : H ⊕ Fin c → Type*} [∀ i,Fintype (D i)]
    (bas : (i : H ⊕ Fin c) → Basis (D i) ℂ (seedPairSpace343 m (s i))) :
    let Γ := normalizedSeedGale341 (literalThird343 s m)
    ∀ Λ : Matrix H (H ⊕ Fin c) ℂ, Λ.rank=Fintype.card H →
      (fixedPairGale (fun i j => (bas i j).val) Λ).rank≤
        (fixedPairGale (fun i j => (bas i j).val) Γ).rank := by
  classical
  let Z := literalThird343 s m
  let Γ := normalizedSeedGale341 Z
  have hZ : Z.rank=c := by
    have hl := (rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hS)).ge.trans
      (Matrix.rank_submatrix_le Z _root_.id Sum.inr)
    exact (by simpa using Matrix.rank_le_card_height Z : Z.rank≤c).antisymm
      (by simpa using hl)
  have hg := fixed_gale_nullity_eq_literal350 s m Γ hZ
    (normalized_seed_gale_relation346 Z hS).symm bas
  dsimp only
  intro Λ hΛ
  obtain ⟨n,hx,hy,hZn,hK⟩ := full_gale_lifts_actual_marks348 s m Λ hΛ
  let n' : Mark293 a b c r := ⟨m.x,m.y,n.z⟩
  have heq : n=n' := by
    cases n
    simpa [n'] using And.intro hx hy
  have hZn' : (literalThird343 s n').rank=c := heq ▸ hZn
  have hK' : LinearMap.ker (literalThird343 s n').mulVecLin=galeRelation Λ := heq ▸ hK
  have hn := fixed_gale_nullity_eq_literal350 s n' Λ hZn' hK' bas
  let G := fixedPairGale (fun i j => (bas i j).val) Γ
  let M := fixedPairGale (fun i j => (bas i j).val) Λ
  have hg' := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have hn' := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hm := LinearMap.finrank_range_add_finrank_ker (literalJac293 m).mulVecLin
  have hnn := LinearMap.finrank_range_add_finrank_ker (literalJac293 n').mulVecLin
  have h := hMax n'
  change finrank ℂ (LinearMap.ker G.mulVecLin) = _ at hg
  change finrank ℂ (LinearMap.ker M.mulVecLin) = _ at hn
  change G.rank + _ = _ at hg'
  change M.rank + _ = _ at hn'
  change (literalJac293 m).rank + _ = _ at hm
  change (literalJac293 n').rank + _ = _ at hnn
  change M.rank≤G.rank
  rw [hg] at hg'
  rw [hn] at hn'
  exact rank_order_transfer351 _ _ _ _ _ _ _ _ hg' hn' hm hnn h

#print axioms literal_max_implies_gale_max351
end
end RectangularH3.FortyEight.SmallWide
