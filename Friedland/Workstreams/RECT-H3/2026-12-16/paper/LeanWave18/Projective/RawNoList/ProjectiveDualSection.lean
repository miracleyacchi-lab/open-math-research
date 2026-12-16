import ProjectivePrescribedFrame

/-! Pull a dual vector of the concrete chart back to the exact selected-column
description used for the fixed-output NoList lemma. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K H L J C I W D T U : Type*} [Field K]
  [Fintype H] [Fintype L] [Fintype J] [Fintype C] [Fintype I] [Fintype W]
  [Fintype D] [Fintype T] [Fintype U]
  [DecidableEq H] [DecidableEq L] [DecidableEq J] [DecidableEq C]

theorem matrix_onto_of_pairing (M : Matrix (D × T) U K)
    (h : ∀ Z : Matrix T D K,
      (∀ u : U, pairing Z (of fun d t => M (d,t) u)=0) → Z=0) :
    Function.Surjective M.mulVec := by
  rw [← Matrix.transpose_transpose M]
  apply (Contact.mulVec_injective_iff_transpose_surjective _).mp
  intro a b hab
  let Z := of fun t d => (a-b) (d,t)
  have hz : Z=0 := by
    apply h
    intro u
    have he := congrFun ((Matrix.mulVec_sub Mᵀ a b).trans
      (show Mᵀ *ᵥ a - Mᵀ *ᵥ b=0 by rw [hab,sub_self])) u
    simpa only [pairing,Z,Matrix.of_apply,Matrix.mulVec_apply_eq_sum,
      Matrix.transpose_apply,Fintype.sum_prod_type,mul_comm,Pi.zero_apply] using he
  apply sub_eq_zero.mp
  exact funext fun ⟨d,t⟩ => congrFun (congrFun hz t) d

theorem pairing_section (Z : Matrix T D K) (S : Matrix I T K) (A : Matrix D I K) :
    pairing Z (A*S) = pairing (S*Z) A :=
  pairing_comp Z S A

abbrev Marked (H L J : Type*) := RecordDomain (Option H) L (Option J)
def anchorPull (Y : Matrix (Option J) (Option J) K) (Z : Matrix (Marked H L J) D K) :
    Alpha H J D K := fun h j d => ∑ u, Y j u * Z (.inl (h,u)) d

def tailPull (Z : Matrix (Marked H L J) D K) :
    Beta H L D K := fun l h d => Z (.inr (l,h)) d

theorem pull_record (es : Option H ↪ Option J) (Y : Matrix (Option J) (Option J) K)
    (w : J→H→K) (hY : ∀ h j, Y j (es h)=selected w h j)
    (Z : Matrix (Marked H L J) D K) :
    recordSection es Y * Z = reconstructed w (anchorPull Y Z) (tailPull Z) := by
  ext ⟨a,j⟩ d
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  cases a with
  | inl h =>
    simp [recordSection,reconstructed,coeff,anchorPull,ite_mul]
  | inr l =>
    cases j <;>
      simp [recordSection,reconstructed,coeff,tailPull,hY,selected,ite_mul,
        Fintype.sum_option]

theorem pull_faithful (Y : Matrix (Option J) (Option J) K) (hY : Y.det≠0)
    (Z : Matrix (Marked H L J) D K) (ha : anchorPull Y Z=0) (hb : tailPull Z=0) :
    Z=0 := by
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY))
  ext z d
  rcases z with ⟨h,j⟩|⟨l,h⟩
  · have hz : (fun u => Z (.inl (h,u)) d) = 0 := by
      apply hi
      rw [Matrix.mulVec_zero]
      exact funext fun k => congrFun (congrFun (congrFun ha h) k) d
    exact congrFun hz j
  · exact congrFun (congrFun (congrFun hb l) h) d

#print axioms matrix_onto_of_pairing
#print axioms pull_record
#print axioms pull_faithful
end
end RectangularH3.Projective
