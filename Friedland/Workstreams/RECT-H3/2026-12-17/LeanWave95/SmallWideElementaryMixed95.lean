import SmallWideElementaryLong95

namespace RectangularH3.SmallWide
open Matrix
open scoped BigOperators
variable {K J S V H : Type*} [Field K] [Infinite K] [Fintype J]
    [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype H]

noncomputable def elementaryMixedRows95 (D : S → Type*) (own : J → S)
    (t : J → K) (w : ∀ s, D s → J → K) (Y : Matrix J V K) (Z : Matrix J H K) :
    (Σ j, Option (D (own j))) → V × H → K :=
  fun iq vh => (Matrix.of (linearVelocityRows91 t (w (own iq.1)) iq.1) * Y) iq.2 vh.1 *
    Z iq.1 vh.2

/-- Full-middle mixed test of SIX_GATES §2.2 when the pooled labels
cover all third slots. Different owner groups can have different kernel
rows and different derivative counts; they all use the same physical Y and Z. -/
theorem elementary_mixed_full95
    (D : S → Type*) [∀ s,Fintype (D s)] (own : J → S)
    (t : J → K) (ht : Function.Injective t)
    (w : ∀ s, D s → J → K) (hw : ∀ s, LinearIndependent K (w s))
    (hz : ∀ s d, ∑ j, w s d j = 0)
    (lab : H ↪ J) (row : ∀ s, V ↪ Option (D s)) :
    ∃ (Y : Matrix J V K) (Z : Matrix J H K),
      Submodule.span K (Set.range (elementaryMixedRows95 D own t w Y Z)) = ⊤ := by
  classical
  let A (s : H) : Matrix V J K :=
    Matrix.of (fun v => linearVelocityRows91 t (w (own (lab s))) (lab s)
      (row (own (lab s)) v))
  have hA (s : H) : LinearIndependent K (A s).row :=
    (linearVelocityRows_independent91 t ht (w _) (hw _) (hz _) (lab s)).comp
      (row _) (row _).injective
  obtain ⟨Y,hY⟩ := shared_short_pool92 (fun _ : H => V) A
    (Function.Embedding.refl H) (fun _ => Function.Embedding.refl V) hA
  let Z : Matrix J H K := fun j h => if j = lab h then 1 else 0
  refine ⟨Y,Z, ?_⟩
  have htSpan : Submodule.span K (Set.range
      (sharedPoolRows92 (fun _ : H => V) (Function.Embedding.refl H) (fun s => A s * Y))) = ⊤ := by
    apply hY.span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sigma,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simp
  apply top_unique
  rw [← htSpan]
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  refine ⟨⟨lab p.1, row (own (lab p.1)) p.2⟩, ?_⟩
  funext vh
  rcases p with ⟨s,v⟩
  rcases vh with ⟨x,h⟩
  by_cases he : s = h
  · subst h
    simp [elementaryMixedRows95, sharedPoolRows92, Z, A, Matrix.mul_apply]
  · have hn : lab s ≠ lab h := fun q => he (lab.injective q)
    simp [elementaryMixedRows95, sharedPoolRows92, Z, he, hn]

#print axioms elementary_mixed_full95
end RectangularH3.SmallWide
