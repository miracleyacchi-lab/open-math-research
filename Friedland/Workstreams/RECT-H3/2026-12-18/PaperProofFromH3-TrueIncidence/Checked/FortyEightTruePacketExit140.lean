import ActualMixedSectionPacket141
import FortyEightMixedGenericCost139
import FortyEightOwnerElim
import FortyEightMixedWidth140

/-! Apply the already verified mixed incidence and moving-cost theorem
directly to a generic pointwise independent genuine radical packet.
The choice of polynomial sections is derived, not presupposed. -/
namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section
variable {r a b c k m N ρ H : ℕ}

theorem true_packet_full_incidence140 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (j : Fin a) (s : Fin k ↪ Fin r) (l : Fin m → Fin r)
    (hl : ∀ o, l o ∈ Set.range s)
    (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ)
    (hρ : 0 < ρ) (hN : ρ ≤ N) (hsize : H+ρ≤m) (budget : ℝ)
    (hP : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : Fin m → PairIndex a b → ℂ,
        (∀ o, v o ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z s).mkQ
          (pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (v o))))))
    (hG : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun o => radial (xAt z o) (yAt z o)) ∧
      finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H ∧
      ((∑ o, finrank ℂ (mixedTangentImage139 z (eval z ∘ T) l o) : ℕ) : ℝ) ≤ budget)) :
    Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      FullIncidence (r+H) ρ budget (fun t j i => z (t,.inr j) * z (t,.inl i))
        (fun t i => z (out t,.inl i))) := by
  have hR : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun i => radial (xAt z (s i)) (yAt z (s i)))) :=
    hG.mono (fun _ h => h.1.comp s s.injective)
  obtain ⟨V,hV,hK⟩ := trueMixedPacket_sections141 T hT j s l hl hR hP
  let u (o : Fin m) (i : Fin a) := V o (.inl (.inl i))
  let v (o : Fin m) (j : Fin b) := V o (.inl (.inr j))
  have hval (z : Marks r a b c → ℂ) (o : Fin m) :
      actualLift139 l u v z o = mixedLiftValue139 (trueLiftWord141 l V) z o := by
    funext j' i
    simp only [actualLift139,mixedLiftValue139,trueLiftWord141, lift, xAt, yAt,
      u, v, map_add,map_mul,eval_X]
  have hCov (z : Marks r a b c → ℂ) (g : Equiv.Perm (Fin r)) (hg : ∀ i, g (s i) = s i) (o : Fin m) :
      actualLift139 l u v (z ∘ markAction a b c g) o = actualLift139 l u v z o := by
    rw [hval,hval]
    exact trueLiftWord_cov141 l s V hl hV z g hg o
  have ht := mixed_generic_cost139 l u v s out hcover hl hCov hsize hρ hN budget
  have hFull := ht ((hG.and hK).mono (by
    rintro z ⟨⟨hRad,hH,hBudget⟩,hRads,hI⟩
    refine ⟨hRad,by simpa only [hval] using hI,eval z ∘ T,?_ ,hH,hBudget⟩
    intro o
    rw [hval,trueLiftWord_eval141]
    change (allRadials z).mkQ _ ∈ jointProjectedContact133 z (eval z ∘ T)
    apply le_iSup (ProjectedContact133 z (eval z ∘ T)) (l o)
    exact Submodule.mem_map.mpr ⟨_,hRads o,rfl⟩))
  obtain ⟨_,hw⟩ := freeze_aux hFull
  exact hw

theorem true_packet_full_incidence_uniform140 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (j : Fin a) (s : Fin k ↪ Fin r) (l : Fin m → Fin r)
    (hl : ∀ o, l o ∈ Set.range s)
    (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ)
    (hρ : 0 < ρ) (hN : ρ ≤ N) (hsize : H+ρ=m)
    (hP : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : Fin m → PairIndex a b → ℂ,
        (∀ o, v o ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z s).mkQ
          (pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (v o))))))
    (hG : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun o => radial (xAt z o) (yAt z o)) ∧
      finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      FullIncidence (r+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ) (fun t j i => z (t,.inr j) * z (t,.inl i))
        (fun t i => z (out t,.inl i))) := by
  apply true_packet_full_incidence140 T hT j s l hl out hcover hρ hN hsize.le _ hP
  refine hG.mono (fun z ⟨hRad,hH⟩ => ⟨hRad,hH,?_⟩)
  have hw := sum_mixed_tangent_le140 z (eval z ∘ T) l hRad
  have he := congrArg (fun n : ℕ => n * (a + b - 2)) hsize.symm
  exact_mod_cast hw.trans_eq he

#print axioms true_packet_full_incidence_uniform140
#print axioms true_packet_full_incidence140
end
end RectangularH3.FortyEight.Mixed
