import X2PrimaryIncidence0857
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Matrix Submodule LinearMap
open scoped Matrix

variable {K : Type*} [Field K]
variable {R I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- Original three-owner coordinates; the shared owner's coefficients
occur only once, in both row banks. -/
def cotypeTriple1352 {κ : Type*} [Ring κ]
    (A : Matrix R I κ) (B : Matrix R J κ) (C : Matrix R L κ) :
    Matrix (R ⊕ R) (I ⊕ J ⊕ L) κ :=
  fromRows (fromCols A (fromCols (-B) 0)) (fromCols A (fromCols 0 (-C)))

private theorem cotype_triple_inl1352 (A : Matrix R I K) (B : Matrix R J K) (C : Matrix R L K)
    (v : I ⊕ J ⊕ L → K) (r : R) :
    (cotypeTriple1352 A B C).mulVec v (.inl r) =
      A.mulVec (v ∘ Sum.inl) r - B.mulVec ((v ∘ Sum.inr) ∘ Sum.inl) r := by
  simp only [cotypeTriple1352,fromRows_mulVec,fromCols_mulVec,Sum.elim_inl,
    Matrix.neg_mulVec,Matrix.zero_mulVec,add_zero,zero_add,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]

private theorem cotype_triple_inr1352 (A : Matrix R I K) (B : Matrix R J K) (C : Matrix R L K)
    (v : I ⊕ J ⊕ L → K) (r : R) :
    (cotypeTriple1352 A B C).mulVec v (.inr r) =
      A.mulVec (v ∘ Sum.inl) r - C.mulVec ((v ∘ Sum.inr) ∘ Sum.inr) r := by
  simp only [cotypeTriple1352,fromRows_mulVec,fromCols_mulVec,Sum.elim_inr,
    Matrix.neg_mulVec,Matrix.zero_mulVec,add_zero,zero_add,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]

/-- The actual triple-row bank detects the zero intersection, and a
triple coordinate witness gives injectivity of this same row bank. -/
theorem cotype_triple_test1352 (A : Matrix R I K) (B : Matrix R J K) (C : Matrix R L K)
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    (hC : Function.Injective C.mulVec) :
    Function.Injective (cotypeTriple1352 A B C).mulVec ↔
      Disjoint (LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin)
        (LinearMap.range A.mulVecLin ⊓ LinearMap.range C.mulVecLin) := by
  constructor
  · intro hT
    apply Submodule.disjoint_def.mpr
    intro x h₁ h₂
    obtain ⟨a,ha⟩ := h₁.1
    obtain ⟨b,hb⟩ := h₁.2
    obtain ⟨c,hc⟩ := h₂.2
    let v := Sum.elim a (Sum.elim b c)
    have hzero : (cotypeTriple1352 A B C).mulVec v = 0 := by
      funext r
      cases r with
      | inl r =>
        rw [cotype_triple_inl1352]
        exact sub_eq_zero.mpr (congrFun (ha.trans hb.symm) r)
      | inr r =>
        rw [cotype_triple_inr1352]
        exact sub_eq_zero.mpr (congrFun (ha.trans hc.symm) r)
    have hv := hT (hzero.trans (mulVec_zero _).symm)
    have ha0 : a = 0 := funext fun j => congrFun hv (.inl j)
    change A.mulVec a = x at ha
    rw [ha0,mulVec_zero] at ha
    exact ha.symm
  · intro h
    change Function.Injective (cotypeTriple1352 A B C).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have ha : A.mulVec (v ∘ Sum.inl) = B.mulVec ((v ∘ Sum.inr) ∘ Sum.inl) := by
      funext r
      have he := congrFun hv (Sum.inl r)
      change (cotypeTriple1352 A B C).mulVec v (.inl r) = 0 at he
      rw [cotype_triple_inl1352] at he
      exact sub_eq_zero.mp he
    have hb : A.mulVec (v ∘ Sum.inl) = C.mulVec ((v ∘ Sum.inr) ∘ Sum.inr) := by
      funext r
      have he := congrFun hv (Sum.inr r)
      change (cotypeTriple1352 A B C).mulVec v (.inr r) = 0 at he
      rw [cotype_triple_inr1352] at he
      exact sub_eq_zero.mp he
    have h0 := Submodule.disjoint_def.mp h (A.mulVec (v ∘ Sum.inl))
      ⟨⟨_,rfl⟩,⟨_,ha.symm⟩⟩ ⟨⟨_,rfl⟩,⟨_,hb.symm⟩⟩
    have h0a := hA (h0.trans (mulVec_zero _).symm)
    have h0b := hB (ha.symm.trans (h0.trans (mulVec_zero _).symm))
    have h0c := hC (hb.symm.trans (h0.trans (mulVec_zero _).symm))
    funext j
    rcases j with (i | j)
    · exact congrFun h0a i
    rcases j with (i | j)
    · exact congrFun h0b i
    · exact congrFun h0c j

theorem cotype_pair_test1352 (A : Matrix R I K) (B : Matrix R J K) :
    Function.Surjective (fromCols A B).mulVec ↔
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := h x
    rw [fromCols_mulVec]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
  · intro h x
    have hx : x ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
    exact ⟨Sum.elim a b,by rw [fromCols_mulVec_sumElim]; exact he⟩

#print axioms cotype_triple_test1352
#print axioms cotype_pair_test1352
end RectangularH3.X2
