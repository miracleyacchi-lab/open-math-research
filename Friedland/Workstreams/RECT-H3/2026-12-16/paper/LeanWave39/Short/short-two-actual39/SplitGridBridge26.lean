import SplitRaw26
import MatrixBlock26
import ProjectedTangent

namespace RectangularH3.Split26

def armCol {a b c r : ℕ} :
    ArmIndex a b c r ≃ Col (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) where
  toFun := Sum.inl
  invFun
    | .inl u => u
    | .inr (.inl (t,_)) => Fin.elim0 t
    | .inr (.inr (.inl (t,_))) => Fin.elim0 t
    | .inr (.inr (.inr (t,_))) => Fin.elim0 t
  left_inv := fun _ => rfl
  right_inv := by
    rintro (u|⟨t,i⟩|⟨t,j⟩|⟨t,k⟩)
    · rfl
    · exact Fin.elim0 t
    · exact Fin.elim0 t
    · exact Fin.elim0 t

/-- The zero-extra-velocity endpoint is the existing literal INT-bound
GridSpan, with no relaxation of the existential witness or quantifier order. -/
theorem grid_of_realized {a b c r : ℕ}
    (hf : Realized (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0)) :
    GridSpan a b c r := by
  obtain ⟨p,hp⟩ := hf
  apply grid_of_complex
  apply complexSpan_of_tangent_matrix (fun t i => x p (.inl t) i)
    (fun t j => y p (.inl t) j) (fun t k => z p (.inl t) k)
  apply reindex_surj (.refl _) armCol _ _ hp
  rintro ⟨i,j,k⟩ ⟨t,u|v|w⟩ <;>
    simp [armCol,tangentMatrix,matrix,eq_comm]

#print axioms grid_of_realized
end RectangularH3.Split26
