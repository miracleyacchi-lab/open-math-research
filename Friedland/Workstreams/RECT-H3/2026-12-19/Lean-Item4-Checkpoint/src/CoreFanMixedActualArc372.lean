import CoreFanMixedContactInput372
import CoreFanMixedLiteralKernel371
import CoreFanMixedRadial381
import CoreFanMixedSameImage370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

/-- Replace an independent singular element of the original full support
by an affine direction in the enlarged flag, while keeping the selected
actual marked conormal and all pair-test images exactly unchanged.
All marks and all conormals remain in the literal incidence. -/
theorem mixed_outer_actual_arc372 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (hSat : stationaryRadials368 m ⊔ stationaryContactSum368 m T =
        stationaryRadials368 m ⊔ stationaryTangencySum368 m T)
    (hFull : T.rank=c) (hf : literalJac293 m *ᵥ (fun p => T p.1 p.2)=0)
    (i : Fin r) (hs : 2≤finrank ℂ (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin))
    (G : Fin a × Fin b → ℂ) (hGi : fixedPairMatrix364 m i *ᵥ G=0)
    (hG : dotProductEquiv ℂ (Fin a × Fin b) G ∈ mixedOuterFlag370 m T) :
    ∃ (u : Fin c → ℂ) (l : (Fin c → ℂ) →ₗ[ℂ] ℂ) (w : Fin r → Fin c → ℂ) (e : Polynomial ℂ),
      e.eval 0≠0 ∧ l (m.z i)=0 ∧ l u=1 ∧ (fixedPairMatrix364 m i*T) *ᵥ u=0 ∧
      let Tt := fun t => T+t • mixedRankOne369 G l
      let mt := fun t : ℂ => (⟨m.x,m.y,fun j => mixedThirdMark369 l (w j) (m.z j) t⟩ :
        Mark293 a b c r)
      mt 0=m ∧
      (∀ t, (mt t).z i=m.z i ∧ Tt t *ᵥ m.z i=T *ᵥ m.z i ∧
        Tt t *ᵥ u=T *ᵥ u+t • G ∧ (fixedPairMatrix364 m i*Tt t) *ᵥ u=0) ∧
      ∀ t, e.eval t≠0 → (Tt t).rank=c ∧
        (∀ j, 1+t*l (w j)≠0) ∧
        (∀ j, LinearMap.range (fixedPairMatrix364 m j*Tt t).mulVecLin=
          LinearMap.range (fixedPairMatrix364 m j*T).mulVecLin) ∧
        literalJac293 (mt t) *ᵥ (fun p => Tt t p.1 p.2)=0 := by
  classical
  obtain ⟨u,hu₀,hu⟩ := stationary_second_form361
    (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin) (m.z i) hs
  obtain ⟨l,hl,hlu⟩ := stationary_linear_interpolation355 (m.z i) u hu (1 : ℂ)
  have hExists (j : Fin r) : ∃ w : Fin c → ℂ,
      (fixedPairMatrix364 m j*T) *ᵥ w=fixedPairMatrix364 m j *ᵥ G :=
    mixed_outer_same_pair_image370 m T hSat G hG j
  choose w hw using hExists
  have hu₀' : (fixedPairMatrix364 m i*T) *ᵥ u=0 := LinearMap.mem_ker.mp hu₀
  obtain ⟨hp,hr⟩ := (mixed_literal_kernel_iff371 m T).mp hf
  obtain ⟨e,he,h0,hFix,hMain⟩ := mixed_fixed_pair_perturbation369 T
    (fixedPairMatrix364 m) m.z G l w i u hw hp hl hlu
  dsimp only
  refine ⟨u,l,w,e,he,hl,hlu,hu₀',?_,?_,?_⟩
  · exact congrArg (fun z => (⟨m.x,m.y,z⟩ : Mark293 a b c r)) (funext h0)
  · intro t
    obtain ⟨hMark,hOriginal,hSing⟩ := hFix t
    refine ⟨hMark,hOriginal,hSing,?_⟩
    rw [← Matrix.mulVec_mulVec,hSing,Matrix.mulVec_add,Matrix.mulVec_smul,hGi,smul_zero,
      add_zero,Matrix.mulVec_mulVec,hu₀']
  · intro t ht
    obtain ⟨hLo,hδ,hMain⟩ := hMain t ht
    have hHi : (T+t • mixedRankOne369 G l).rank≤c := by
      simpa using Matrix.rank_le_card_width (T+t • mixedRankOne369 G l)
    have hLo' : c≤(T+t • mixedRankOne369 G l).rank := by
      simpa only [hFull] using hLo
    refine ⟨hHi.antisymm hLo',hδ,fun j => (hMain j).2,?_⟩
    apply (mixed_literal_kernel_iff371 _ _).mpr
    refine ⟨?_,mixed_rank_one_radials381 m T G l hr (mixed_outer_radial370 m T G hG) t⟩
    intro j
    have hSame := mixed_pair_fix_of_xy381 m
      (⟨m.x,m.y,fun k => mixedThirdMark369 l (w k) (m.z k) t⟩ : Mark293 a b c r) rfl rfl j
    rw [hSame]
    exact (hMain j).1

#print axioms mixed_outer_actual_arc372
end
end RectangularH3.FortyEight.SmallWide
