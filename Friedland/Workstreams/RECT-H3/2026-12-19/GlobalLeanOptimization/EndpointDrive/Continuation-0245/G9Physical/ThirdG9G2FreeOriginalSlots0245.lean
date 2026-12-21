import ThirdW2RightChart0113

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
variable {K L : Type*} [Field K] [Fintype L] {m : ℕ}

/-- A disjoint block of original labelled coordinates free over the
already-parametrized ordinary chart. No matter which G2 radical branch
is visited, every old coefficient keeps its literal value. -/
def g2FreeOriginalSlots0245 (d : MvPolynomial (Fin m) K) (e : L ≃ Fin (Fintype.card L)) :
    W2.KernelChart d L (Fintype.card L) :=
  let k := Fintype.card L
  let D := rename (Fin.castAdd k) d
  ⟨D,g7AppendPathMap d k,fun l =>
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away D) (X (Fin.natAdd m (e l)))⟩

theorem g2_free_original_slots_read0245 (d : MvPolynomial (Fin m) K)
    (e : L ≃ Fin (Fintype.card L)) (z : Fin m → K) (hz : eval z d ≠ 0)
    (v : L → K) : W2.ReadKernelChart d (g2FreeOriginalSlots0245 d e) z hz v := by
  let s := v ∘ e.symm
  have he := g7_append_old_parameters z s d
  let t : Fin (m+Fintype.card L) → K := Fin.addCases z s
  refine ⟨t,fun h => hz (he.symm.trans h),?_,?_⟩
  · funext l
    exact (g7_append_new_slot_value d z s hz (e l)).trans (by simp [s])
  · intro φ
    exact g7_append_path_specialization d z s hz φ

#print axioms g2_free_original_slots_read0245
end
end RectangularH3.ThirdG9
