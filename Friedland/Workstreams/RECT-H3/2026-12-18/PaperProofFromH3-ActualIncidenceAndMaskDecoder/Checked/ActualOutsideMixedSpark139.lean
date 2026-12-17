import ActualOutsideMixedPolynomial139

/-! Full spark for mixed packets, assuming only that each of the finitely
many lifted polynomial directions is fixed by permutations fixing the selected labels. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k m N ρ : ℕ}

theorem outside_mixed_relation_transport139 (W : MixedLiftWord139 r a b c m)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (G : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin N))
    (hs : ∀ l, G (s l) = s l) (ho : ∀ l, G (out l) = out (g l))
    (hL : ∀ l, mixedLiftValue139 W (z ∘ markAction a b c G) l = mixedLiftValue139 W z l) (v : Fin N → ℂ) :
    v ∈ outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out ↔
      v ∘ g ∈ outsideMixedRelationSpace139 (mixedLiftValue139 W (z ∘ markAction a b c G)) (z ∘ markAction a b c G) s out := by
  let zm := z ∘ markAction a b c G
  have hR (l : Fin N) : outsideRadial133 zm out l = outsideRadial133 z out (g l) := by
    change radial (xAt z (G (out l))) (yAt z (G (out l))) = _
    rw [ho]
  have hS (l : Fin k) : radial (xAt zm (s l)) (yAt zm (s l)) =
      radial (xAt z (s l)) (yAt z (s l)) := by
    change radial (xAt z (G (s l))) (yAt z (G (s l))) = _
    rw [hs]
  have hmL (l : Fin m) : mixedLiftValue139 W zm l = mixedLiftValue139 W z l := hL l
  have hv : (∑ l, (v ∘ g) l • outsideRadial133 zm out l) =
      (∑ l, v l • outsideRadial133 z out l) := by
    simp only [hR,Function.comp_apply]
    exact Equiv.sum_comp g (fun l => v l • outsideRadial133 z out l)
  rw [outside_mixed_relation_decomposition139,outside_mixed_relation_decomposition139]
  change (∃ d : Fin k → ℂ, ∃ e : Fin m → ℂ,
    (∑ l, v l • outsideRadial133 z out l) = _) ↔
    (∃ d : Fin k → ℂ, ∃ e : Fin m → ℂ,
      (∑ l, (v ∘ g) l • outsideRadial133 zm out l) =
        (∑ l, d l • radial (xAt zm (s l)) (yAt zm (s l))) +
          (∑ l, e l • mixedLiftValue139 W zm l))
  simp only [hv,hS,hmL]

theorem outside_mixed_restriction_transport139 (W : MixedLiftWord139 r a b c m)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (G : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin N))
    (hs : ∀ l, G (s l) = s l) (ho : ∀ l, G (out l) = out (g l))
    (hL : ∀ l, mixedLiftValue139 W (z ∘ markAction a b c G) l = mixedLiftValue139 W z l)
    (t u : Fin ρ ↪ Fin N) (hgu : ∀ i, g (t i) = u i) :
    (outsideMixedRelationSpace139 (mixedLiftValue139 W (z ∘ markAction a b c G)) (z ∘ markAction a b c G) s out).map (restrict28 t) =
      (outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out).map (restrict28 u) := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    let v := f ∘ g.symm
    have he : v ∘ g = f := by funext j; simp [v]
    have hv : v ∈ outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out := by
      apply (outside_mixed_relation_transport139 W z s out G g hs ho hL v).mpr
      rwa [he]
    refine ⟨v,hv,?_⟩
    funext i
    change f (g.symm (u i)) = f (t i)
    rw [←hgu,Equiv.symm_apply_apply]
  · rintro ⟨f,hf,rfl⟩
    have hv := (outside_mixed_relation_transport139 W z s out G g hs ho hL f).mp hf
    refine ⟨f ∘ g,hv,?_⟩
    funext i
    change f (g (t i)) = f (u i)
    rw [hgu]

theorem outside_mixed_projection_equal_open139 (W : MixedLiftWord139 r a b c m)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ)
    (hw : ∀ z (G : Equiv.Perm (Fin r)), (∀ l, G (s l) = s l) → ∀ l,
      mixedLiftValue139 W (z ∘ markAction a b c G) l = mixedLiftValue139 W z l) :
    Contact.Generic (fun z : Marks r a b c → ℂ => ∀ t u : Fin ρ ↪ Fin N,
      finrank ℂ ((outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out).map (restrict28 t)) =
      finrank ℂ ((outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out).map (restrict28 u))) := by
  classical
  obtain ⟨P,hP,hconst⟩ := generic_projection_constant28 (actualMixedRelationMatrix139 W s out)
    (outsideMixedEmbed139 (k := k) (u := m)) ρ
  have hsym := Contact.generic_forall (fun g => generic_mark_reindex134 hP g)
  apply (hP.and hsym).mono
  rintro z ⟨hz,hperm⟩ t u
  obtain ⟨g,hgu⟩ := Equiv.Perm.exists_extending_pair t u t.injective u.injective
  obtain ⟨G,hGs,hGo⟩ := extend_outside_perm134 s out hcover g
  let zm := z ∘ markAction a b c G
  have H := hconst z zm hz (hperm G) t
  rw [← outside_mixed_relation_polynomial139 W z s out,← outside_mixed_relation_polynomial139 W zm s out] at H
  rw [outside_mixed_restriction_transport139 W z s out G g hGs hGo (hw z G hGs) t u hgu] at H
  exact H

def ActualMixedRelationFrame139 (W : MixedLiftWord139 r a b c m) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) : Prop :=
  ∃ C : Matrix (Fin N) (Fin ρ) ℂ, FullSpark134 C ∧
    ∃ A : Matrix (Fin m) (Fin ρ) ℂ, ∀ e,
      (∑ i, C i e • outsideRadial133 z out i) -
       (∑ l, A l e • mixedLiftValue139 W z l) ∈ OutsideSelectedRadials133 z s

theorem actual_outside_mixed_spark_open139 (W : MixedLiftWord139 r a b c m)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (hcover : Set.range out = (Set.range s)ᶜ)
    (hw : ∀ z (G : Equiv.Perm (Fin r)), (∀ l, G (s l) = s l) → ∀ l,
      mixedLiftValue139 W (z ∘ markAction a b c G) l = mixedLiftValue139 W z l) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ρ ≤ finrank ℂ (outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out) →
        ActualMixedRelationFrame139 (ρ := ρ) W z s out) := by
  classical
  apply (outside_mixed_projection_equal_open139 (ρ := ρ) W s out hcover hw).mono
  intro z hRanks hr
  obtain ⟨C,hcol,hSpark⟩ := relation_spark28 (outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out) hr hRanks
  choose y hy using fun e => outside_mixed_relation_equation139 (mixedLiftValue139 W z) z s out (C.col e) (hcol e)
  let A : Matrix (Fin m) (Fin ρ) ℂ := Matrix.of fun l e => y e l
  exact ⟨C,hSpark,A,hy⟩

#print axioms outside_mixed_projection_equal_open139
#print axioms actual_outside_mixed_spark_open139
end
end RectangularH3.FortyEight.Mixed
