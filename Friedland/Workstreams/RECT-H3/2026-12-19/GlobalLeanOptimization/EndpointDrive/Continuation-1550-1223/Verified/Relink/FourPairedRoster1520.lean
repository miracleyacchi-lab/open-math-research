import FourPairedLeaveOne1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- True paired roster of V24 §6.17: each exceptional source uses the
slope of one distinct ordinary source, but its own extra B coordinate. -/
def pairedIndex1520 {M δ:ℕ} (sel:Fin δ↪Fin M) : Fin (M+δ)→Fin M :=
  Fin.addCases id sel

def pairedY1520 {B M δ:ℕ} (Y:Matrix (Fin B) (Fin M) ℂ) :
    Matrix (Fin (B+δ)) (Fin (M+δ)) ℂ :=
  fun h j=>Fin.addCases
    (fun i=>Fin.addCases (fun v=>Y v i) (fun _=>0) h)
    (fun s=>if h=Fin.natAdd B s then 1 else 0) j

/-- Every unpaired coordinate is in the span of different-slope
columns and its own column. The sole missing coordinate for an
ordinary source i with partner sel j=i is the partner's own B axis.
A partner's own slice has full B span after omitting its donor. -/
theorem paired_span_roster1520 {B M δ:ℕ}
    (Y:Matrix (Fin B) (Fin M) ℂ) (sel:Fin δ↪Fin M)
    (t:Fin M→ℂ) (ht:Function.Injective t)
    (hY:∀i:Fin M,∀z:Fin B→ℂ,∃w:Fin M→ℂ,w i=0 ∧ Y.mulVec w=z)
    (i:Fin (M+δ)) (v:Fin (B+δ))
    (hAvoid:∀j:Fin δ, i=Fin.castAdd δ (sel j)→v≠Fin.natAdd B j) :
    ∃ w:Fin (M+δ)→ℂ,
      (∀j, j≠i→(t∘pairedIndex1520 sel) j=(t∘pairedIndex1520 sel) i→w j=0) ∧
      (pairedY1520 (δ:=δ) Y).mulVec w=Pi.single v 1 := by
  classical
  induction v using Fin.addCases with
  | left v =>
    obtain ⟨w,hw,hYw⟩:=hY (pairedIndex1520 sel i) (Pi.single v 1)
    let w' : Fin (M+δ)→ℂ:=Fin.addCases w (fun _=>0)
    refine ⟨w',?_,?_⟩
    · intro j _ hj
      have he:=ht hj
      induction j using Fin.addCases with
      | left j =>
        simp only [pairedIndex1520,Fin.addCases_left,id_eq] at he
        simp only [w',Fin.addCases_left]
        rw [he];exact hw
      | right j => simp only [w',Fin.addCases_right]
    · funext u
      induction u using Fin.addCases with
      | left u =>
        change (∑ j,pairedY1520 Y (Fin.castAdd δ u) j*w' j)=_
        rw [Fin.sum_univ_add]
        simp only [pairedY1520,w',Fin.addCases_left,Fin.addCases_right,mul_zero,Finset.sum_const_zero,add_zero]
        change Y.mulVec w u=(Pi.single (Fin.castAdd δ v) (1:ℂ) : Fin (B+δ)→ℂ) (Fin.castAdd δ u)
        rw [hYw]
        simp [Pi.single_apply,Fin.castAdd_inj]
      | right u =>
        change (∑ j,pairedY1520 Y (Fin.natAdd B u) j*w' j)=_
        rw [Fin.sum_univ_add]
        simp only [pairedY1520,w',Fin.addCases_left,Fin.addCases_right,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
        have hne:Fin.castAdd δ v≠Fin.natAdd B u := by
          intro he
          have h:=congrArg Fin.val he
          change v.val=B+u.val at h
          exact (Nat.not_le_of_gt v.isLt) (by omega)
        simp [Ne.symm hne]
  | right v =>
    let w:Fin (M+δ)→ℂ:=Pi.single (Fin.natAdd M v) 1
    refine ⟨w,?_,?_⟩
    · intro j hji hjs
      by_cases he:j=Fin.natAdd M v
      · subst j
        have hs:=ht hjs
        simp only [pairedIndex1520,Fin.addCases_right] at hs
        induction i using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left,id_eq] at hs
          subst i
          exact (hAvoid v rfl rfl).elim
        | right i =>
          simp only [Fin.addCases_right] at hs
          have := sel.injective hs
          subst i
          exact (hji rfl).elim
      · simp [w,he]
    · funext u
      change (∑ j,pairedY1520 Y u j*w j)=_
      simp [w,Pi.single_apply,mul_ite,pairedY1520,Fin.addCases_right]

#print axioms paired_span_roster1520
end
end RectangularH3.Four.V24
