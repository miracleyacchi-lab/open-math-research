import SmallWidePrivateSources93

namespace RectangularH3.SmallWide
open scoped BigOperators
variable {K S V H : Type*} [Field K] [Fintype S]

/-- Private middle coordinates combine independent local lists without any
restriction on overlap of their third coordinates or their local row counts. -/
noncomputable def privateMixedRows94 (I D : S → Type*)
    (mid : (Σ s, D s) ↪ V) (B : ∀ s, I s → D s × H → K) :
    (Σ s, I s) → V × H → K :=
  fun p vh => Function.extend (fun d => mid ⟨p.1,d⟩)
    (fun d => B p.1 p.2 (d,vh.2)) (fun _ => 0) vh.1

theorem private_mixed_independent94 (I D : S → Type*) [∀ s, Fintype (I s)]
    (mid : (Σ s, D s) ↪ V) (B : ∀ s, I s → D s × H → K)
    (hB : ∀ s, LinearIndependent K (B s)) :
    LinearIndependent K (privateMixedRows94 I D mid B) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h p
  suffices hc : (∑ i : I p.1, f ⟨p.1,i⟩ • B p.1 i) = 0 by
    exact Fintype.linearIndependent_iff.mp (hB p.1) _ hc p.2
  funext z
  have he := congrFun h (mid ⟨p.1,z.1⟩,z.2)
  simp only [Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply, privateMixedRows94] at he ⊢
  rw [Finset.sum_eq_single p.1] at he
  · have hinj : Function.Injective (fun d : D p.1 => mid ⟨p.1,d⟩) :=
      fun i j hij => eq_of_heq (Sigma.mk.inj_iff.mp (mid.injective hij)).2
    simpa only [hinj.extend_apply] using he
  · intro s _ hs
    have hn : ¬ ∃ d : D s, mid ⟨s,d⟩ = mid ⟨p.1,z.1⟩ := by
      rintro ⟨d,hd⟩
      exact hs (congrArg Sigma.fst (mid.injective hd))
    simp [Function.extend_apply' _ _ _ hn]
  · simp

#print axioms private_mixed_independent94
end RectangularH3.SmallWide
