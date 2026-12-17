import ActualOutsidePolynomial134

/-! Full permutation transport of actual outside relation spaces,
fixing every selected label (not just their set). -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N ρ : ℕ}

def selectedOutsideEquiv134 (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ) : Fin k ⊕ Fin N ≃ Fin r := by
  classical
  have ho (i : Fin N) : out i ∉ Set.range s := by
    have he : out i ∈ Set.range out := Set.mem_range_self i
    rwa [hcover] at he
  refine Equiv.ofBijective (Sum.elim s out) ⟨?_,?_⟩
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (s.injective he)
    · exact (ho j ⟨i,he⟩).elim
    · exact (ho i ⟨j,he.symm⟩).elim
    · exact congrArg Sum.inr (out.injective he)
  · intro i
    by_cases h : i ∈ Set.range s
    · obtain ⟨j,hj⟩ := h
      exact ⟨.inl j,hj⟩
    · have hi : i ∈ Set.range out := by rw [hcover]; exact h
      obtain ⟨j,hj⟩ := hi
      exact ⟨.inr j,hj⟩

theorem extend_outside_perm134 (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ) (g : Equiv.Perm (Fin N)) :
    ∃ G : Equiv.Perm (Fin r), (∀ l, G (s l) = s l) ∧ (∀ l, G (out l) = out (g l)) := by
  let f := selectedOutsideEquiv134 s out hcover
  let G := (f.symm.trans (Equiv.sumCongr (Equiv.refl _) g)).trans f
  have h₁ (l : Fin k) : f (.inl l) = s l := rfl
  have h₂ (l : Fin N) : f (.inr l) = out l := rfl
  refine ⟨G, ?_,?_⟩
  · intro l
    change f ((Equiv.sumCongr (Equiv.refl _) g) (f.symm (s l))) = s l
    rw [←h₁,Equiv.symm_apply_apply]
    rfl
  · intro l
    change f ((Equiv.sumCongr (Equiv.refl _) g) (f.symm (out l))) = out (g l)
    rw [←h₂ l,Equiv.symm_apply_apply]
    rfl

theorem outside_relation_transport134 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (G : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin N))
    (hs : ∀ l, G (s l) = s l) (ho : ∀ l, G (out l) = out (g l)) (v : Fin N → ℂ) :
    v ∈ outsideRelationSpace133 w z s out ↔
      v ∘ g ∈ outsideRelationSpace133 w (z ∘ markAction a b c G) s out := by
  let zm := z ∘ markAction a b c G
  have hR (l : Fin N) : outsideRadial133 zm out l = outsideRadial133 z out (g l) := by
    change radial (xAt z (G (out l))) (yAt z (G (out l))) = _
    rw [ho]
  have hS (l : Fin k) : radial (xAt zm (s l)) (yAt zm (s l)) =
      radial (xAt z (s l)) (yAt z (s l)) := by
    change radial (xAt z (G (s l))) (yAt z (G (s l))) = _
    rw [hs]
  have hL (l : Fin k) : selectedLift133 w zm s l = selectedLift133 w z s l := by
    change actual (z ∘ markAction a b c G) (s l) (eval (z ∘ markAction a b c G) ∘ w) = _
    rw [hw]
    change actual z (G (s l)) (eval z ∘ w) = _
    rw [hs]
  have hv : (∑ l, (v ∘ g) l • outsideRadial133 zm out l) =
      (∑ l, v l • outsideRadial133 z out l) := by
    simp only [hR,Function.comp_apply]
    exact Equiv.sum_comp g (fun l => v l • outsideRadial133 z out l)
  rw [outside_relation_decomposition134,outside_relation_decomposition134]
  change (∃ d : Fin k → ℂ, ∃ e : Fin k → ℂ,
    (∑ l, v l • outsideRadial133 z out l) = _) ↔
    (∃ d : Fin k → ℂ, ∃ e : Fin k → ℂ,
      (∑ l, (v ∘ g) l • outsideRadial133 zm out l) =
        (∑ l, d l • radial (xAt zm (s l)) (yAt zm (s l))) +
          (∑ l, e l • selectedLift133 w zm s l))
  simp only [hv,hS,hL]

theorem outside_restriction_transport134 (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (G : Equiv.Perm (Fin r)) (g : Equiv.Perm (Fin N))
    (hs : ∀ l, G (s l) = s l) (ho : ∀ l, G (out l) = out (g l))
    (t u : Fin ρ ↪ Fin N) (hgu : ∀ i, g (t i) = u i) :
    (outsideRelationSpace133 w (z ∘ markAction a b c G) s out).map (restrict28 t) =
      (outsideRelationSpace133 w z s out).map (restrict28 u) := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    let v := f ∘ g.symm
    have he : v ∘ g = f := by funext j; simp [v]
    have hv : v ∈ outsideRelationSpace133 w z s out := by
      apply (outside_relation_transport134 w hw z s out G g hs ho v).mpr
      rwa [he]
    refine ⟨v,hv,?_⟩
    funext i
    change f (g.symm (u i)) = f (t i)
    rw [←hgu,Equiv.symm_apply_apply]
  · rintro ⟨f,hf,rfl⟩
    have hv := (outside_relation_transport134 w hw z s out G g hs ho f).mp hf
    refine ⟨f ∘ g,hv,?_⟩
    funext i
    change f (g (t i)) = f (u i)
    rw [hgu]

theorem generic_mark_reindex134 {P : (Marks r a b c → ℂ) → Prop} (h : Contact.Generic P)
    (g : Equiv.Perm (Fin r)) : Contact.Generic (fun z => P (z ∘ markAction a b c g)) := by
  obtain ⟨f,hf,hP⟩ := h
  let p := markAction a b c g
  refine ⟨rename p f,?_,fun z hz => hP _ (by simpa only [p,eval_rename] using hz)⟩
  intro he
  exact hf ((rename_injective p p.injective) (by simpa using he))

end
end RectangularH3.FortyEight.Mixed
