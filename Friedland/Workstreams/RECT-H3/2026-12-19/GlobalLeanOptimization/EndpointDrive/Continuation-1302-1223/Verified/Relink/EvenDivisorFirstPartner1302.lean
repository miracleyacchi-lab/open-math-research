import EvenDivisorMarkedMoment1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- Actual first-partner maps in V24 §6.157: each receiver uses its own
distinct marks for the first s=k-2 coordinates and the same initial
constant row for the two ordinary coordinates. -/
def firstPartnerP1_1302 {k D q s : ℕ} (hk : 0<k)
    (α : Fin q × Fin s ↪ Fin D) (g : Fin q)
    (v : Fin (k+D)→ℂ) : Fin s ⊕ Fin 2 → ℂ
  | .inl j => v (predecessor1302 k D (α (g,j)))
  | .inr j => if j.val=0 then v ⟨0,by omega⟩ else 0

def firstPartnerP2_1302 {k D s : ℕ} (hk : 0<k)
    (v : Fin (k+D)→ℂ) : Fin s ⊕ Fin 2 → ℂ
  | .inl _ => 0
  | .inr j => if j.val=1 then v ⟨0,by omega⟩ else 0

/-- The simultaneous derivative image in the ordinary quotients is
literally onto, with coefficients of unused marks free. The same Y
and all marked kernel vectors are used for every receiver and mark i. -/
theorem first_partner_actual_surj1302 {k D q s : ℕ} (hk : 0<k)
    (α : Fin q × Fin s ↪ Fin D)
    (t : Fin (k+2*D)→ℂ)
    (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
    (w : Fin D→Fin (k+2*D)→ℂ)
    (h0 : ∀ i, Y ⟨0,by omega⟩ i=1)
    (hw : ∀ j, Y.mulVec (w j)=0)
    (hd : ∀ j, Y.mulVec (fun i=>t i*w j i)=
        fun i=>if i=predecessor1302 k D j then 1 else 0)
    (i : Fin (k+2*D)) (target : Fin q → (Fin s ⊕ Fin 2)→ℂ) :
    ∃ v : Fin (k+2*D)→ℂ, ∃ c1 c2 : Fin q→ℂ,
      Y.mulVec v=0 ∧
      ∀ (g : Fin q) (j : Fin s ⊕ Fin 2),
        firstPartnerP1_1302 hk α g (Y.mulVec (fun l=>t l*v l)) j +
        c1 g*firstPartnerP1_1302 hk α g (fun l=>Y l i) j +
        c2 g*firstPartnerP2_1302 (s:=s) hk (fun l=>Y l i) j = target g j := by
  classical
  let c1 : Fin q→ℂ := fun g=>target g (.inr 0)
  let c2 : Fin q→ℂ := fun g=>target g (.inr 1)
  let req : Fin q × Fin s → ℂ :=
    fun (g,j)=>target g (.inl j)-c1 g*Y (predecessor1302 k D (α (g,j))) i
  let coeff : Fin D→ℂ := Function.extend α req (fun _=>0)
  have hc (g : Fin q) (j : Fin s) : coeff (α (g,j))=req (g,j) :=
    α.injective.extend_apply _ _ _
  let v : Fin (k+2*D)→ℂ := ∑ j : Fin D, coeff j • w j
  have hv : Y.mulVec v=0 := by
    change Y.mulVecLin v=0
    unfold v
    rw [map_sum]
    simp [map_smul,hw]
  have hscale : (fun l=>t l*v l)=
      ∑ j : Fin D, coeff j • (fun l=>t l*w j l) := by
    funext l
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hvd : Y.mulVec (fun l=>t l*v l)=
      ∑ j : Fin D, coeff j • (fun b : Fin (k+D)=>
        if b=predecessor1302 k D j then (1:ℂ) else 0) := by
    rw [hscale]
    change Y.mulVecLin _=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    exact congrArg (coeff j • ·) (hd j)
  have hpred (j : Fin D) :
      Y.mulVec (fun l=>t l*v l) (predecessor1302 k D j)=coeff j := by
    rw [hvd]
    simp [Finset.sum_apply,Pi.smul_apply,(predecessor_injective1302 k D).eq_iff]
  have hzero : Y.mulVec (fun l=>t l*v l) ⟨0,by omega⟩=0 := by
    rw [hvd]
    have hn (j : Fin D) : (⟨0,by omega⟩ : Fin (k+D)) ≠ predecessor1302 k D j := by
      intro h
      have hh := congrArg Fin.val h
      dsimp [predecessor1302] at hh
      omega
    simp [Finset.sum_apply,Pi.smul_apply,hn]
  refine ⟨v,c1,c2,hv,?_⟩
  intro g j
  cases j with
  | inl l =>
    simp only [firstPartnerP1_1302,firstPartnerP2_1302,hpred,hc,req,mul_zero,add_zero]
    ring
  | inr l =>
    fin_cases l <;>
    simp [firstPartnerP1_1302,firstPartnerP2_1302,hzero,h0,c1,c2]

#print axioms first_partner_actual_surj1302
end RectangularH3.EvenDivisor
