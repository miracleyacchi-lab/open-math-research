import ActualOwnerJoin142
import ActualOwnerExposure142

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {r a b c p n : ℕ}

/-- Produce a genuine full-only packet for the mixed selector. The local
bounds are imposed on projected Hessian kernels, not on ambient planes.
The proof imposes all exposure tests on the same actual marks. -/
theorem actualFullOwnerPacket142 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (j : Fin a) (f : Fin p ↪ Fin r) (hr : b ≤ r) (hd : p+n ≤ b)
    (hR : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l))))
    (hxy : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (xAt z ∘ f) ∧ LinearIndependent ℂ (yAt z ∘ f)))
    (hD : Contact.Generic (fun z => ∀ i, n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i)))) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ U : Fin p × Fin n → PairIndex a b → ℂ,
      (∀ o, U o ∈ radical z (eval z ∘ T) (f o.1)) ∧
      LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z f).mkQ
        (pairLift (xAt z (f o.1)) (yAt z (f o.1)) (splitPair a b (U o))))) := by
  classical
  choose V hV hgen using fun i : Fin p =>
    actualOwnerSections142 T hT j (f i) hR (hD.mono (fun _ h => h i))
  have hex (i : Fin p) : Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (fun q : { q : Fin p // q ≠ i } =>
       (span ℂ (insert (yAt z (f i))
          (Set.range (fun l j => eval z (V i l (.inl (.inr j))))))).mkQ (yAt z (f q.val)))) := by
    have hcard : Fintype.card { q : Fin p // q ≠ i } = p - 1 := by
      simp [Fintype.card_subtype_compl]
    let e := Fintype.equivFinOfCardEq hcard
    let g : Fin (p-1) ↪ Fin r := e.symm.toEmbedding.trans
      ((⟨Subtype.val, Subtype.val_injective⟩ : { q : Fin p // q ≠ i } ↪ Fin p).trans f)
    have hg : f i ∉ Set.range g := by
      rintro ⟨q,hq⟩
      exact (e.symm q).property (f.injective hq)
    have hdi : p - 1 + (1+n) ≤ b := by have := i.isLt; omega
    exact (actualOwnerExposure142 (V i) (f i) (hV i) hr hdi g hg).mono
      (fun z hh => by simpa [g,Function.comp_def] using hh.comp e e.injective)
  apply ((hxy.and (Contact.generic_forall hgen)).and (Contact.generic_forall hex)).mono
  rintro z ⟨⟨⟨hx,hy⟩,hW⟩,he⟩
  let U (i : Fin p) (l : Fin n) (q : PairIndex a b) := eval z (V i l (.inl q))
  refine ⟨fun o => U o.1 o.2,fun o => (hW o.1).1 o.2,?_⟩
  apply actualOwnerJoin142 z f U hx hy (fun i => ?_) he
  have hi := (hW i).2
  simp_rw [trueLiftWord_eval141] at hi
  exact hi

#print axioms actualFullOwnerPacket142
end
end RectangularH3.FortyEight.Mixed
