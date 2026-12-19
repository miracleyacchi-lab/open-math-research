import CoreFanFullStationaryClosure366
import CoreFanFullStationaryShadow367

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

def stationaryRadials368 {a b c r : ℕ} (m : Mark293 a b c r) :
    Submodule ℂ (Fin a × Fin b → ℂ) :=
  Submodule.span ℂ (Set.range fun i (p : Fin a × Fin b) => m.x i p.1*m.y i p.2)

def stationaryContactSum368 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) : Submodule ℂ (Fin a × Fin b → ℂ) :=
  ⨆ i, contactImage132 (literalBorderFirst365 m T i) (literalBorderHess365 m T i)
    (literalPairMatrix362 m i).mulVecLin

def stationaryTangencySum368 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) : Submodule ℂ (Fin a × Fin b → ℂ) :=
  ⨆ i, (LinearMap.ker (literalBorderFirst365 m T i)).map (literalPairMatrix362 m i).mulVecLin

set_option maxHeartbeats 1700000 in
/-- The full-support shadow saturation: after quotienting the original
marked radials, the actual contact image already spans the entire actual
tangency complement. The proof keeps the same seed for every label and
every ambient annihilating form. -/
theorem literal_full_support_saturation368 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) :
    ∃ g : Fin r → MvPolynomial (Arm293 a b c r ⊕ J) ℂ,
      (∀ i, g i ≠ 0) ∧
      ∀ (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ),
        (∀ y : Arm293 a b c r → ℂ,
          ((literalJacPoly294 a b c r).map (eval y)).rank≤Fintype.card I) →
        (∀ n : Mark293 a b c r, (literalJac293 n).rank≤(literalJac293 m).rank) →
        literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 →
        (∀ i, 2 ≤ finrank ℂ (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin)) →
        let y := literalMarkPack294 m
        let D := eval (Sum.elim y (fun _ : J => 0)) (fanRawPolyDen307 s)
        let x := Sum.elim y (fun j => D⁻¹*T (s (.inr j)).1 (s (.inr j)).2)
        D≠0 → (∀ i, eval x (g i)≠0) →
          stationaryRadials368 m ⊔ stationaryContactSum368 m T =
            stationaryRadials368 m ⊔ stationaryTangencySum368 m T := by
  classical
  choose g hg hShadow using fun i : Fin r => actual_full_stationary_shadow366 s i
  refine ⟨g,hg,fun m T hR hMax hf hs => ?_⟩
  dsimp only
  intro hD hGuard
  apply le_antisymm
  · apply sup_le_sup_left
    apply iSup_le
    intro i
    apply le_trans _ (le_iSup
      (fun j => (LinearMap.ker (literalBorderFirst365 m T j)).map
        (literalPairMatrix362 m j).mulVecLin) i)
    rintro w ⟨⟨v,aux⟩,hv,rfl⟩
    exact ⟨v,LinearMap.mem_ker.mpr
      ((border_radical132 _ _ v).mp ⟨aux,hv⟩).1,rfl⟩
  · apply sup_le le_sup_left
    apply iSup_le
    intro i w hw
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    obtain ⟨p,rfl⟩ := (dotProductEquiv ℂ (Fin a × Fin b)).surjective φ
    have hr (j : Fin r) : ∑ q : Fin a × Fin b, m.x j q.1*m.y j q.2*p q=0 := by
      have hj : (fun q : Fin a × Fin b => m.x j q.1*m.y j q.2) ∈
          stationaryRadials368 m ⊔ stationaryContactSum368 m T :=
        (show stationaryRadials368 m ≤ stationaryRadials368 m ⊔ stationaryContactSum368 m T
          from le_sup_left) (Submodule.subset_span ⟨j,rfl⟩)
      have hh := (Submodule.mem_dualAnnihilator _).mp hφ _ hj
      change p ⬝ᵥ (fun q : Fin a × Fin b => m.x j q.1*m.y j q.2)=0 at hh
      rw [dotProduct_comm] at hh
      exact hh
    have hj (j : Fin r) : dotProductEquiv ℂ (Fin a × Fin b) p ∈
        (contactImage132 (literalBorderFirst365 m T j) (literalBorderHess365 m T j)
          (literalPairMatrix362 m j).mulVecLin).dualAnnihilator :=
      (Submodule.dualAnnihilator_anti
        ((le_iSup (fun k => contactImage132 (literalBorderFirst365 m T k)
          (literalBorderHess365 m T k) (literalPairMatrix362 m k).mulVecLin) j).trans le_sup_right)) hφ
    obtain ⟨u,hui,hu⟩ := stationary_second_form361 (LinearMap.ker (fixedPairMatrix364 m i*T).mulVecLin)
      (m.z i) (hs i)
    have hu' : (fixedPairMatrix364 m i*T) *ᵥ u=0 := LinearMap.mem_ker.mp hui
    have hh := hShadow i m T u hR hMax hf hu hu' hD (hGuard i) p hr hj
    apply (Submodule.mem_dualAnnihilator (dotProductEquiv ℂ (Fin a × Fin b) p)).mp
      (stationary_range_annihilates_pair367 m T i p hh) _ hw

#print axioms literal_full_support_saturation368
end
end RectangularH3.FortyEight.SmallWide
