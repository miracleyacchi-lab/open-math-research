import FourPairedRoster1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Original ordinary weights extended by zero on every partner axis;
for a marked test at a partner, the first weight is subtracted with
its actual donor coefficient ratio. The actual pairedY kernel and
equal-slope support restriction are proved on the SAME roster. -/
def pairedAdjustedWeight1716 {M δ:ℕ} (sel:Fin δ↪Fin M)
    (w0 w:Fin M→ℂ) (s:Fin δ) : Fin (M+δ)→ℂ :=
  Fin.addCases (fun i=>w i-(w (sel s)/w0 (sel s))*w0 i) (fun _=>0)

theorem paired_adjusted_mark1716 {B M δ:ℕ}
    (Y:Matrix (Fin B) (Fin M) ℂ) (sel:Fin δ↪Fin M) (t:Fin M→ℂ) (ht:Function.Injective t)
    (w0 w:Fin M→ℂ) (hw0:Y.mulVec w0=0) (hw:Y.mulVec w=0)
    (h0:∀i,w0 i≠0) (s:Fin δ) :
    let w':=pairedAdjustedWeight1716 sel w0 w s
    (pairedY1520 (δ:=δ) Y).mulVec w'=0 ∧
    w' (Fin.castAdd δ (sel s))=0 ∧
    (∀i:Fin δ,w' (Fin.natAdd M i)=0) ∧
    (∀j,j≠Fin.natAdd M s→w' j≠0→
      t (pairedIndex1520 sel j)≠t (pairedIndex1520 sel (Fin.natAdd M s))) := by
  classical
  dsimp only
  let w':=pairedAdjustedWeight1716 sel w0 w s
  have hD:w' (Fin.castAdd δ (sel s))=0:=by
    simp only [w',pairedAdjustedWeight1716,Fin.addCases_left]
    field_simp [h0 (sel s)]
    ring
  have hP(i:Fin δ):w' (Fin.natAdd M i)=0:=by simp [w',pairedAdjustedWeight1716]
  refine ⟨?_,hD,hP,?_⟩
  · funext h
    induction h using Fin.addCases with
    | left h=>
      change (∑ j,pairedY1520 Y (Fin.castAdd δ h) j*w' j)=0
      rw [Fin.sum_univ_add]
      simp only [pairedY1520,w',pairedAdjustedWeight1716,Fin.addCases_left,
        Fin.addCases_right,mul_zero,Finset.sum_const_zero,add_zero,mul_sub,
        Finset.sum_sub_distrib]
      have hread : (∑ i,Y h i*(w (sel s)/w0 (sel s)*w0 i))=
          (w (sel s)/w0 (sel s))*(Y.mulVec w0 h):=by
        rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hread,hw0]
      simp only [Pi.zero_apply,mul_zero,sub_zero]
      exact congrFun hw h
    | right h=>
      change (∑ j,pairedY1520 Y (Fin.natAdd B h) j*w' j)=0
      rw [Fin.sum_univ_add]
      simp [pairedY1520,w',pairedAdjustedWeight1716]
  · intro j _ hn he
    induction j using Fin.addCases with
    | left j=>
      simp only [pairedIndex1520,Fin.addCases_left,Fin.addCases_right,id_eq] at he
      have hEq:=ht he
      subst j
      exact hn hD
    | right j=>exact hn (hP j)

#print axioms paired_adjusted_mark1716
end
end RectangularH3.Four.V24
