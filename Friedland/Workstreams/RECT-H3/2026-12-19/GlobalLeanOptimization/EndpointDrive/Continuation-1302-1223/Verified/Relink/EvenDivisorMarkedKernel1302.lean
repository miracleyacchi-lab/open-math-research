import EvenDivisorFirstPartner1302
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.EvenDivisor
open Matrix Module
open scoped BigOperators

/-- Exact span of the marked kernel, not only a lower bound on the
rank of selected derivative columns. V24 §6.157 requires this to
separate the unused D-f rows after the first f conditions are paid. -/
theorem marked_kernel_exact1302 {k D : ℕ}
    (t : Fin (k+2*D)→ℂ)
    (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
    (w : Fin D→Fin (k+2*D)→ℂ)
    (hY : Function.Surjective Y.mulVec)
    (hw : ∀ j,Y.mulVec (w j)=0)
    (hd : ∀ j,Y.mulVec (fun i=>t i*w j i)=
      fun i=>if i=predecessor1302 k D j then 1 else 0) :
    let W : Matrix (Fin (k+2*D)) (Fin D) ℂ := fun i j=>w j i
    Function.Injective W.mulVec ∧ LinearMap.range W.mulVecLin=LinearMap.ker Y.mulVecLin := by
  classical
  dsimp
  let W : Matrix (Fin (k+2*D)) (Fin D) ℂ := fun i j=>w j i
  let C : Matrix (Fin D) (Fin (k+2*D)) ℂ :=
    fun j i=>Y (predecessor1302 k D j) i*t i
  have hCW : C*W=1 := by
    ext i j
    have h := congrFun (hd j) (predecessor1302 k D i)
    change (∑ l, Y (predecessor1302 k D i) l*(t l*w j l))= _ at h
    simp only [(predecessor_injective1302 k D).eq_iff] at h
    change (∑ l, (Y (predecessor1302 k D i) l*t l)*w j l)=(1 : Matrix (Fin D) (Fin D) ℂ) i j
    rw [Matrix.one_apply,←h]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hI : Function.Injective W.mulVec := by
    intro u v h
    have hc := congrArg C.mulVec h
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hCW,
      Matrix.one_mulVec,Matrix.one_mulVec] at hc
    exact hc
  refine ⟨hI,?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    obtain ⟨c,rfl⟩:=hv
    change Y.mulVec (W.mulVec c)=0
    have hYW : Y*W=0 := by
      ext i j
      have h:=congrFun (hw j) i
      change (∑ l, Y i l*w j l)=0
      exact h
    rw [Matrix.mulVec_mulVec,hYW,Matrix.zero_mulVec]
  · change finrank ℂ (LinearMap.ker Y.mulVecLin) ≤ finrank ℂ (LinearMap.range W.mulVecLin)
    have hI' : Function.Injective W.mulVecLin := hI
    have hY' : Function.Surjective Y.mulVecLin := hY
    have hd := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [LinearMap.range_eq_top.mpr hY',finrank_top,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    rw [LinearMap.finrank_range_of_inj hI',
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega

/-- The f selected full-partner equations kill precisely their marked
coordinates in the original ker Y. This is the coefficient-space
restriction required before dividing the residual D-f equations by epsilon. -/
theorem marked_kernel_selected_vanish_iff1302 {k D q s : ℕ}
    (α : Fin q × Fin s ↪ Fin D)
    (t : Fin (k+2*D)→ℂ)
    (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
    (w : Fin D→Fin (k+2*D)→ℂ)
    (hd : ∀ j,Y.mulVec (fun i=>t i*w j i)=
      fun i=>if i=predecessor1302 k D j then 1 else 0)
    (c : Fin D→ℂ) :
    (∀ g j,Y.mulVec (fun i=>t i*(∑ l,c l*w l i))
        (predecessor1302 k D (α (g,j)))=0) ↔
    (∀ g j,c (α (g,j))=0) := by
  classical
  have hread (j : Fin D) :
      Y.mulVec (fun i=>t i*(∑ l,c l*w l i)) (predecessor1302 k D j)=c j := by
    change (∑ i,Y (predecessor1302 k D j) i*(t i*(∑ l,c l*w l i)))=_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h (l : Fin D) : (∑ i : Fin (k+2*D),
        Y (predecessor1302 k D j) i*(t i*(c l*w l i))) =
        c l*(if j=l then 1 else 0) := by
      have he:=congrFun (hd l) (predecessor1302 k D j)
      change (∑ i,Y (predecessor1302 k D j) i*(t i*w l i))= _ at he
      simp only [(predecessor_injective1302 k D).eq_iff] at he
      rw [←he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [h]
    simp [mul_ite]
  simp_rw [hread]

#print axioms marked_kernel_exact1302
#print axioms marked_kernel_selected_vanish_iff1302
end RectangularH3.EvenDivisor
