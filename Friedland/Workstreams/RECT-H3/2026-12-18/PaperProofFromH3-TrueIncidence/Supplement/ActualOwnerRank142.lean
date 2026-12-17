import ActualMixedSectionPacket141

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c n : ℕ}

theorem actualOwnerWitness142 (T : ConormalWord133 r a b c)
    (z : Marks r a b c → ℂ) (i : Fin r)
    (h : n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) i)) :
    ∃ u : Fin n → PairIndex a b → ℂ,
      (∀ l, u l ∈ radical z (eval z ∘ T) i) ∧
      LinearIndependent ℂ (fun l => (allRadials z).mkQ
        (pairLift (xAt z i) (yAt z i) (splitPair a b (u l)))) := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  choose u hrad hu using fun l => Submodule.mem_map.mp (v l).property
  refine ⟨u,hrad,?_⟩
  have hh := hv.map' (ProjectedContact133 z (eval z ∘ T) i).subtype (by simp)
  have he : (fun l => (allRadials z).mkQ
        (pairLift (xAt z i) (yAt z i) (splitPair a b (u l)))) =
      (ProjectedContact133 z (eval z ∘ T) i).subtype ∘ v := funext hu
  rw [he]
  exact hh

/-- Local directions are genuine Hessian radical directions. Their
extensions fix only the owner label while rank is tested modulo all radials. -/
theorem actualOwnerSections142 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (j : Fin a) (i : Fin r)
    (hR : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l))))
    (hD : Contact.Generic (fun z => n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) i))) :
    ∃ V : Fin n → PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ,
      (∀ l z (g : Equiv.Perm (Fin r)), g i = i →
        ∀ q, eval (z ∘ markAction a b c g) (V l q) = eval z (V l q)) ∧
      Contact.Generic (fun z =>
        (∀ l, (fun q => eval z (V l (.inl q))) ∈ radical z (eval z ∘ T) i) ∧
        LinearIndependent ℂ (fun l => (allRadials z).mkQ
          (mixedLiftValue139 (trueLiftWord141 (fun _ => i) V) z l))) := by
  classical
  obtain ⟨z,⟨⟨⟨hRz,hDz⟩,hmax⟩,hfree⟩⟩ :=
    (((hR.and hD).and (max_rank28 (trueLocalBlock141 T i))).and
      (free_marks_open141 (r := r) (b := b) (c := c) j)).nonempty
  obtain ⟨u,hu,hind⟩ := actualOwnerWitness142 T z i hDz
  let s : Fin 1 ↪ Fin r := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hs : i ∈ Set.range s := ⟨0,rfl⟩
  choose V hV hcov hker using fun l => trueLocalSection_invariant141 T hT z s i
    hs hfree hmax (u l) (hu l)
  let W := trueLiftWord141 (fun _ => i) V
  have ev (l : Fin n) : mixedLiftValue139 W z l =
      pairLift (xAt z i) (yAt z i) (splitPair a b (u l)) :=
    (trueLiftWord_eval141 _ V z l).trans (congrArg (fun u : PairIndex a b → ℂ =>
      pairLift (xAt z i) (yAt z i) (splitPair a b u)) (funext (hV l)))
  have hv : LinearIndependent ℂ (fun l => (allRadials z).mkQ
      (mixedLiftValue139 W z l)) := by simpa only [ev] using hind
  have P := polynomial_packet_rank_open141 W (Function.Embedding.refl (Fin r)) z hRz hv
  refine ⟨V,fun l z g hg => hcov l z g (fun _ => hg),((Contact.generic_forall hker).and P).mono ?_⟩
  intro x hx
  refine ⟨fun l => ?_, hx.2⟩
  apply (project_radical _ _ _).mp
  refine ⟨fun p => eval x (V l (.inr p)),?_⟩
  have he := hx.1 l
  rw [trueLocalBlock_eval141] at he
  have hq : Sum.elim (fun q : PairIndex a b => eval x (V l (.inl q)))
      (fun q : Fin c => eval x (V l (.inr q))) = eval x ∘ V l := by
    funext q
    cases q <;> rfl
  rw [hq]
  exact he

#print axioms actualOwnerWitness142
#print axioms actualOwnerSections142
end
end RectangularH3.FortyEight.Mixed
