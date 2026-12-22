import HigherActualT0ContactReadbackRelink1300
import FiveCoreScalarLocalPivotsRelink1300

namespace RectangularH3.LowDeficit
open RectangularH3.FiveCorePoles.Cotangent RectangularH3.Contact Matrix MvPolynomial
open scoped BigOperators

/-- Two original marks, denoted by the Bool coordinates. The remaining
axes are I and J; the two cross directions are oriented by their row. -/
abbrev TwoContactCells (I J : Type*) := ((Bool × J) ⊕ (I × Bool)) ⊕ Bool

def higherTwoMarkedDiagonal {I J : Type*} (p : (Bool ⊕ I) × (Bool ⊕ J)) : Prop :=
  ∃ b : Bool, p = (.inl b,.inl b)

def higherTwoContactCell {I J : Type*} :
    TwoContactCells I J ↪ {p : (Bool ⊕ I) × (Bool ⊕ J) // ¬ higherTwoMarkedDiagonal p} where
  toFun := Sum.elim
    (Sum.elim (fun (b,j) => ⟨(.inl b,.inr j),by rintro ⟨_,h⟩; cases h⟩)
      (fun (i,b) => ⟨(.inr i,.inl b),by rintro ⟨_,h⟩; cases h⟩))
    (fun b => ⟨(.inl b,.inl (!b)),by
      rintro ⟨q,h⟩
      have h₁ : b=q := Sum.inl.inj (congrArg Prod.fst h)
      have h₂ : (!b)=q := Sum.inl.inj (congrArg Prod.snd h)
      cases b <;> simp_all⟩)
  inj' := by
    rintro ((⟨b,j⟩ | ⟨i,b⟩) | b) ((⟨d,l⟩ | ⟨r,d⟩) | d) h
    all_goals have h' := congrArg Subtype.val h
    all_goals simp_all

/-- The exact literal union: every nonradial cell in one of the two
actual domains appears, and no outside/outside cell is introduced. -/
theorem higher_two_contact_cell_range {I J : Type*}
    (p : {p : (Bool ⊕ I) × (Bool ⊕ J) // ¬ higherTwoMarkedDiagonal p}) :
    p ∈ Set.range higherTwoContactCell ↔
      (∃ b : Bool, p.val.1 = .inl b) ∨ (∃ b : Bool, p.val.2 = .inl b) := by
  rcases p with ⟨⟨b|i,d|j⟩,hp⟩
  · have h : d = !b := by
      cases b <;> cases d <;> simp_all [higherTwoMarkedDiagonal]
    subst d
    exact ⟨fun _ => Or.inl ⟨b,rfl⟩,fun _ => ⟨.inr b,rfl⟩⟩
  · exact ⟨fun _ => Or.inl ⟨b,rfl⟩,fun _ => ⟨.inl (.inl (b,j)),rfl⟩⟩
  · exact ⟨fun _ => Or.inr ⟨d,rfl⟩,fun _ => ⟨.inl (.inr (i,d)),rfl⟩⟩
  · simp only [Sum.inr_ne_inl,exists_false,or_self,iff_false]
    rintro ⟨((⟨b,r⟩|⟨r,b⟩)|b),h⟩
    all_goals have h' := congrArg Subtype.val h
    all_goals cases h'

/-- Literal original dual small-support/no-discount test: if E fits in
the two-contact union, the diagonal-zero full record admits an explicit
joint E×E pivot. On this same nonzero open no nonzero covector can
annihilate the actual images of both selected tangent domains. -/
theorem higher_two_contact_pivot_no_common_normal
    {I J : Type*} [Fintype I] [Fintype J] {E : ℕ}
    (size : E ≤ Fintype.card (TwoContactCells I J)) :
    let Cell := {p : (Bool ⊕ I) × (Bool ⊕ J) // ¬ higherTwoMarkedDiagonal p}
    Generic (fun z : Fin E × Cell → ℂ =>
      ∀ ell : (Fin E → ℂ) →ₗ[ℂ] ℂ,
        (∀ u : TwoContactCells I J, ell (fun h => z (h,higherTwoContactCell u)) = 0) →
        ell = 0) := by
  classical
  dsimp only
  let Cell := {p : (Bool ⊕ I) × (Bool ⊕ J) // ¬ higherTwoMarkedDiagonal p}
  let j : Fin E ↪ TwoContactCells I J :=
    (Fin.castLEEmb size).trans (Fintype.equivFin (TwoContactCells I J)).symm.toEmbedding
  let e : Unit → Fin E ↪ Cell := fun _ => j.trans higherTwoContactCell
  let M := markedScalarEntries (H := Fin E) (higherTwoMarkedDiagonal (I:=I) (J:=J))
  apply (common_marked_scalar_local_pivots _ e).mono
  intro z hn ell hell
  let Q : Matrix (Fin E) (Fin E) ℂ := Matrix.of fun h r => z (h,e () r)
  have hQ : ((M.submatrix id (fun r => (e () r).val)).map (eval z)) = Q := by
    ext h r
    have hnmark : ¬ higherTwoMarkedDiagonal (e () r).val := (e () r).property
    change eval z (if q : ¬ higherTwoMarkedDiagonal (e () r).val then
      X (h,⟨(e () r).val,q⟩) else 0) = z (h,e () r)
    simp [hnmark]
  have hd : Q.det ≠ 0 := by
    have hh := hn.1 ()
    rw [(eval z).map_det,RingHom.mapMatrix_apply] at hh
    exact hQ ▸ hh
  have hs : Function.Surjective Q.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := hs x
  have he : Q.mulVec v = ∑ r, v r • (fun h => z (h,e () r)) := by
    funext h
    simp [Matrix.mulVec,dotProduct,Q,Finset.sum_apply,mul_comm]
  rw [he,map_sum]
  simp only [map_smul,LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  rw [show ell (fun h => z (h,e () r)) = 0 from hell (j r),smul_zero]

#print axioms higher_two_contact_cell_range
#print axioms higher_two_contact_pivot_no_common_normal
end RectangularH3.LowDeficit
