import ActualOutsideJet134

/-! The exact moving correction puts the outside incidence in the image
of the product of the selected genuine tangent images. This is the
OLD_CODE_GROWTH/TORUS incidence estimate before its local cost bounds. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N ρ : ℕ}

def selectedTangentImage134 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (s : Fin k ↪ Fin r) (l : Fin k) :
    Submodule ℂ (PairSpace a b ⧸ actualContactPreimage133 z T) :=
  (LinearMap.range (pairLift (xAt z (s l)) (yAt z (s l)))).map
    (actualContactPreimage133 z T).mkQ

def outsideIncidence134 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (out : Fin N ↪ Fin r) (C : Matrix (Fin N) (Fin ρ) ℂ) :
    Submodule ℂ (Fin ρ → PairSpace a b ⧸ actualContactPreimage133 z T) :=
  span ℂ (Set.range (fun p : Fin N × Fin b => fun e : Fin ρ =>
    C p.1 e • (actualContactPreimage133 z T).mkQ (Pi.single (M := fun _ : Fin b => Fin a → ℂ) p.2 (xAt z (out p.1)))))

theorem actual_moving_incidence_bound134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hz : ContactWordPoint133 w z) (ht : IsConormal133 z T)
    (hm : ∀ x, Gale.rankC ((actualRelationMatrix134 w s out).map (eval x)) ≤
      Gale.rankC ((actualRelationMatrix134 w s out).map (eval z)))
    (C : Matrix (Fin N) (Fin ρ) ℂ) (A : Matrix (Fin k) (Fin ρ) ℂ)
    (hEq : ∀ e, (∑ i, C i e • outsideRadial133 z out i) -
      (∑ l, A l e • selectedLift133 w z s l) ∈ OutsideSelectedRadials133 z s) :
    finrank ℂ (outsideIncidence134 z T out C) ≤ ∑ l, finrank ℂ (selectedTangentImage134 z T s l) := by
  let U := selectedTangentImage134 z T s
  let F : (∀ l, U l) →ₗ[ℂ] (Fin ρ → PairSpace a b ⧸ actualContactPreimage133 z T) :=
    LinearMap.pi fun e => ∑ l, A l e • ((U l).subtype.comp (LinearMap.proj l))
  have hRange : outsideIncidence134 z T out C ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨o,j⟩,rfl⟩
    obtain ⟨D,hD,hE⟩ := actual_outside_jet134 w z T s out hcover hz ht hm C A hEq o j
    let f (l : Fin k) : U l :=
      ⟨(actualContactPreimage133 z T).mkQ (D l),Submodule.mem_map.mpr ⟨D l,hD l,rfl⟩⟩
    refine ⟨f,?_⟩
    funext e
    simp only [F,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,f]
    exact (hE e).symm
  refine (Submodule.finrank_mono hRange).trans ((LinearMap.finrank_range_le F).trans ?_)
  rw [Module.finrank_pi_fintype]

theorem strict_actual_spark_incidence134 (h : Strict a b c) (hc : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (s : Fin k ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (hcover : Set.range out = (Set.range s)ᶜ) (hb : 2*(k-1) < b) :
    ∃ (w : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c),
      WordEquivariant133 w ∧ WordInKernel133 w ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => eval z ∘ T ≠ 0 ∧ ContactWordPoint133 w z ∧
        (finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) + ρ ≤ k →
          ∃ C : Matrix (Fin N) (Fin ρ) ℂ, FullSpark134 C ∧
          finrank ℂ (outsideIncidence134 z (eval z ∘ T) out C) ≤
            ∑ l, finrank ℂ (selectedTangentImage134 z (eval z ∘ T) s l))) := by
  obtain ⟨w,T,hw,hk,hTe,hTk,ho⟩ := strict_actual_outside_frame134 (ρ := ρ) h hc hfail hex s out hcover hb
  have hm := max_rank28 (actualRelationMatrix134 w s out)
  refine ⟨w,T,hw,hk,hTe,hTk,(ho.and hm).mono ?_⟩
  rintro z ⟨⟨hne,hp,hFrame⟩,hM⟩
  refine ⟨hne,hp,?_⟩
  intro hSize
  obtain ⟨C,hspark,A,hEq⟩ := hFrame hSize
  exact ⟨C,hspark,actual_moving_incidence_bound134 w z (eval z ∘ T) s out hcover hp
    (hTk z) hM C A hEq⟩

#print axioms actual_moving_incidence_bound134
#print axioms strict_actual_spark_incidence134
end
end RectangularH3.FortyEight.Mixed
