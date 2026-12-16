import FoldRestriction52
import FreeColumns28
import FortyEightRowMinor

/-!
Fixed-label part of FORTYEIGHT §1.3. After any previously prescribed
cells, freely chosen additional scalar labels cost one dimension each up
to capacity on a common nonempty open. The new label is a genuine
decomposable outer product, not an unconstrained matrix.
-/
namespace RectangularH3.FortyEight.Wide67
open Module MvPolynomial
noncomputable section
variable {a b n d : ℕ}

/-- Decomposable coordinate cells survive in every quotient, enough for
a basis. No transversality of the prior subspace is assumed. -/
theorem coordinate_supply (S : Submodule ℂ (Pair31 a b))
    (h : n ≤ finrank ℂ (Pair31 a b ⧸ S)) :
    ∃ e : Fin n ↪ FCell52 a b, LinearIndependent ℂ (S.mkQ ∘ Layout52.basis52 ∘ e) := by
  have ht : Submodule.span ℂ (Set.range (S.mkQ ∘ Layout52.basis52)) = ⊤ := by
    apply top_unique
    intro u _
    obtain ⟨x,rfl⟩ := S.mkQ_surjective u
    rw [← Layout52.coord_expand x,map_sum]
    apply Submodule.sum_mem
    intro q _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,rfl⟩)
  have hc : n ≤ finrank ℂ (Submodule.span ℂ (Set.range (S.mkQ ∘ Layout52.basis52))) := by
    rw [ht,finrank_top]
    exact h
  exact get_independent (S.mkQ ∘ Layout52.basis52) hc

def scalars (n : ℕ) (T : Pair31 a b →ₗ[ℂ] (Fin d → ℂ)) :
    Matrix (Fin d) (Fin n) (MvPolynomial (Marks25 n a b) ℂ) :=
  Matrix.of fun l j => ∑ q : FCell52 a b,
    (X (j,Sum.inr q.1) * X (j,Sum.inl q.2)) * C (T (Layout52.basis52 q) l)

theorem scalars_eval (T : Pair31 a b →ₗ[ℂ] (Fin d → ℂ)) (z : Marks25 n a b → ℂ) :
    ((scalars n T).map (eval z)).col = T ∘ Radial25 z := by
  funext j l
  change eval z (scalars n T l j) = T (Radial25 z j) l
  have h := congrArg (fun w : Fin d → ℂ => w l)
    (congrArg T (Layout52.coord_expand (Radial25 z j)))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [scalars,Matrix.of_apply,map_sum,map_mul,eval_X,eval_C,Layout52.coord,
    LinearMap.comp_apply,LinearMap.proj_apply,Radial25] using h

theorem scalar_open (S : Submodule ℂ (Pair31 a b))
    (h : n ≤ finrank ℂ (Pair31 a b ⧸ S)) :
    Contact.Generic (fun z : Marks25 n a b → ℂ => LinearIndependent ℂ (S.mkQ ∘ Radial25 z)) := by
  obtain ⟨e,he⟩ := coordinate_supply S h
  let z : Marks25 n a b → ℂ := fun p => p.2.elim (atom52 (e p.1).2) (atom52 (e p.1).1)
  have hz : Radial25 z = Layout52.basis52 ∘ e := rfl
  let L := (Module.finBasis ℂ (Pair31 a b ⧸ S)).equivFun
  let T := L.toLinearMap.comp S.mkQ
  have hi : LinearIndependent ℂ ((scalars n T).map (eval z)).col := by
    rw [scalars_eval,hz]
    exact he.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  apply (independent_open28 (scalars n T) z hi).mono
  intro y hy
  rw [scalars_eval] at hy
  exact LinearIndependent.of_comp L.toLinearMap hy

/-- Correct all fresh radial values without changing a single value on
the entire prescribed span. The open is chosen before the functional
and its requested right hand sides. -/
theorem scalar_correct (S : Submodule ℂ (Pair31 a b))
    (h : n ≤ finrank ℂ (Pair31 a b ⧸ S)) :
    Contact.Generic (fun z : Marks25 n a b → ℂ =>
      ∀ (F : Pair31 a b →ₗ[ℂ] ℂ) (p : Fin n → ℂ),
        ∃ G : Pair31 a b →ₗ[ℂ] ℂ,
          (∀ x ∈ S, G x = F x) ∧ (∀ i, G (Radial25 z i) = p i)) := by
  apply (scalar_open S h).mono
  intro z hz F p
  obtain ⟨H,hH⟩ := Layout52.independent_extension52 (S.mkQ ∘ Radial25 z) hz
    (fun i => p i - F (Radial25 z i))
  refine ⟨H.comp S.mkQ + F,?_,?_⟩
  · intro x hx
    have hx' : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    rw [LinearMap.add_apply,LinearMap.comp_apply,hx',map_zero,zero_add]
  · intro i
    have hv : H (S.mkQ (Radial25 z i)) = p i - F (Radial25 z i) := hH i
    rw [LinearMap.add_apply,LinearMap.comp_apply,hv,sub_add_cancel]

#print axioms coordinate_supply
#print axioms scalar_open
#print axioms scalar_correct
end
end RectangularH3.FortyEight.Wide67
