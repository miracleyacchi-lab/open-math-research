import ActualMixedInvariantSections141
import ActualMixedFreeOrbit141
import ActualMixedPacketRank141

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
open scoped BigOperators Matrix
noncomputable section
variable {r a b c k m : ℕ}

def trueLiftWord141 (l : Fin m → Fin r)
    (V : Fin m → PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ) :
    MixedLiftWord139 r a b c m :=
  fun o j i => X (.inl (l o,.inr j)) * V o (.inl (.inl i)) +
    V o (.inl (.inr j)) * X (.inl (l o,.inl i))

theorem trueLiftWord_eval141 (l : Fin m → Fin r)
    (V : Fin m → PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ)
    (z : Marks r a b c → ℂ) (o : Fin m) :
    mixedLiftValue139 (trueLiftWord141 l V) z o =
      pairLift (xAt z (l o)) (yAt z (l o))
        (splitPair a b (fun q => eval z (V o (.inl q)))) := by
  funext j i
  simp [mixedLiftValue139,trueLiftWord141,pairLift,splitPair,lift]

theorem trueLiftWord_cov141 (l : Fin m → Fin r) (s : Fin k ↪ Fin r)
    (V : Fin m → PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ)
    (hl : ∀ o, l o ∈ Set.range s)
    (hV : ∀ o z (g : Equiv.Perm (Fin r)), (∀ i, g (s i) = s i) →
      ∀ q, eval (z ∘ markAction a b c g) (V o q) = eval z (V o q))
    (z : Marks r a b c → ℂ) (g : Equiv.Perm (Fin r)) (hg : ∀ i, g (s i) = s i)
    (o : Fin m) :
    mixedLiftValue139 (trueLiftWord141 l V) (z ∘ markAction a b c g) o =
      mixedLiftValue139 (trueLiftWord141 l V) z o := by
  have hgo : g (l o) = l o := by obtain ⟨i,hi⟩ := hl o; rw [← hi,hg i]
  funext j i
  simp only [mixedLiftValue139,trueLiftWord141,map_add,map_mul,eval_X,hV o z g hg]
  change z (.inl (g (l o),.inr j)) * _ + _ * z (.inl (g (l o),.inl i)) = _
  rw [hgo]

/-- Extend a pointwise genuine packet to one choice of globally covariant
polynomial velocities and rank independence on a common principal open. -/
theorem trueMixedPacket_sections141 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (j : Fin a) (s : Fin k ↪ Fin r) (l : Fin m → Fin r)
    (hl : ∀ o, l o ∈ Set.range s)
    (hR : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun i => radial (xAt z (s i)) (yAt z (s i)))))
    (hP : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ v : Fin m → PairIndex a b → ℂ,
        (∀ o, v o ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z s).mkQ
          (pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (v o)))))) :
    ∃ V : Fin m → PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ,
      (∀ o z (g : Equiv.Perm (Fin r)), (∀ i, g (s i) = s i) →
        ∀ q, eval (z ∘ markAction a b c g) (V o q) = eval z (V o q)) ∧
      Contact.Generic (fun z =>
        (∀ o, (fun q => eval z (V o (.inl q))) ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z s).mkQ
          (mixedLiftValue139 (trueLiftWord141 l V) z o))) := by
  classical
  have hm := Contact.generic_forall (fun o : Fin m => max_rank28 (trueLocalBlock141 T (l o)))
  obtain ⟨z,⟨⟨⟨hvR,⟨v,hv,hi⟩⟩,hmax⟩,hfree⟩⟩ :=
    (((hR.and hP).and hm).and (free_marks_open141 (r := r) (b := b) (c := c) j)).nonempty
  choose V hV hcov hker using (fun o => trueLocalSection_invariant141 T hT z s (l o)
    (hl o) hfree (hmax o) (v o) (hv o))
  let W := trueLiftWord141 l V
  have ev (o : Fin m) : mixedLiftValue139 W z o =
      pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (v o)) :=
    (trueLiftWord_eval141 l V z o).trans (congrArg (fun u : PairIndex a b → ℂ =>
      pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b u)) (funext (hV o)))
  have P := polynomial_packet_rank_open141 W s z hvR (by simpa only [ev] using hi)
  refine ⟨V,hcov,((Contact.generic_forall hker).and P).mono ?_⟩
  intro x hx
  refine ⟨fun o => ?_, hx.2⟩
  apply (project_radical _ _ _).mp
  refine ⟨fun p => eval x (V o (.inr p)),?_⟩
  have he := hx.1 o
  rw [trueLocalBlock_eval141] at he
  have hq : Sum.elim (fun q : PairIndex a b => eval x (V o (.inl q)))
      (fun q : Fin c => eval x (V o (.inr q))) = eval x ∘ V o := by
    funext q
    cases q <;> rfl
  rw [hq]
  exact he

#print axioms trueLiftWord_cov141
#print axioms trueMixedPacket_sections141
end
end RectangularH3.FortyEight.Mixed
