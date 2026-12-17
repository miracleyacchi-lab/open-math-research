import SmallWideActualSharedShort92

namespace RectangularH3.SmallWide
open Matrix
open scoped BigOperators
variable {K J D V H : Type*} [Field K] [Infinite K] [Fintype J] [Fintype D]
    [DecidableEq J] [Fintype V] [DecidableEq V] [Fintype H]

noncomputable def elementaryClusterRows95
    (t : J → K) (w : D → J → K) (Y : Matrix J V K) (Z : Matrix J H K) :
    J × Option D → V × H → K :=
  fun iq vh => (Matrix.of (linearVelocityRows91 t w iq.1) * Y) iq.2 vh.1 * Z iq.1 vh.2

/-- The full-middle elementary clause of SIX_GATES §2.2 for a long
cluster: choose one original label for each third slot, and project the
literal regular tests to middle width at most the local row count.
The actual regular row span fills the ambient projected tensor block. -/
theorem elementary_long_full95
    (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (hw : LinearIndependent K w) (hz : ∀ d, ∑ j, w d j = 0)
    (lab : H ↪ J) (row : V ↪ Option D) :
    ∃ (Y : Matrix J V K) (Z : Matrix J H K),
      Submodule.span K (Set.range (elementaryClusterRows95 t w Y Z)) = ⊤ := by
  classical
  let A (s : H) : Matrix V J K :=
    Matrix.of (fun v => linearVelocityRows91 t w (lab s) (row v))
  have hA (s : H) : LinearIndependent K (A s).row :=
    (linearVelocityRows_independent91 t ht w hw hz (lab s)).comp row row.injective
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
  refine ⟨(lab p.1, row p.2), ?_⟩
  funext vh
  by_cases he : p.1 = vh.2
  · simp [elementaryClusterRows95, sharedPoolRows92, Z, A, he, Matrix.mul_apply]
  · have hn : lab p.1 ≠ lab vh.2 := fun h => he (lab.injective h)
    simp [elementaryClusterRows95, sharedPoolRows92, Z, he, hn]

#print axioms elementary_long_full95
end RectangularH3.SmallWide
