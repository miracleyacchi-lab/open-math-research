import EvenDivisorPencilChain1405
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The actual finite polynomial-coefficient pencil action. Its
square nonzero determinant is a single open condition in P,Q. -/
def pencilCoeff1405 {K : Type*} [CommRing K] {k : ℕ}
    (P Q:Matrix (Fin k) (Fin (k+1)) K) :
    Matrix (Fin (k+1)×Fin k) (Fin k×Fin (k+1)) K :=
  fun r s=>(if r.1.val=s.1.val then P r.2 s.2 else 0)+
    (if r.1.val=s.1.val+1 then Q r.2 s.2 else 0)

def pencilCoeffBlock1405 {k : ℕ} (x:Fin k×Fin (k+1)→ℂ)
    (r:ℕ) (j:Fin (k+1)) : ℂ :=
  if h:r<k then x (⟨r,h⟩,j) else 0

theorem pencilCoeff_row1405 {k : ℕ}
    (P Q:Matrix (Fin k) (Fin (k+1)) ℂ)
    (x:Fin k×Fin (k+1)→ℂ) (r:Fin (k+1)) (i:Fin k) :
    (pencilCoeff1405 P Q *ᵥ x) (r,i)=
      (P*ᵥpencilCoeffBlock1405 x r.val) i +
      if r.val=0 then 0 else (Q*ᵥpencilCoeffBlock1405 x (r.val-1)) i := by
  classical
  change (∑ s:Fin k×Fin (k+1),
      ((if r.val=s.1.val then P i s.2 else 0)+
        (if r.val=s.1.val+1 then Q i s.2 else 0))*x s)=_
  simp only [add_mul,Finset.sum_add_distrib,Fintype.sum_prod_type]
  congr 1
  · by_cases hr:r.val<k
    · let s:Fin k:=⟨r.val,hr⟩
      rw [Finset.sum_eq_single s]
      · simp [s,pencilCoeffBlock1405,hr,Matrix.mulVec,dotProduct]
      · intro a _ ha
        have hn:r.val≠a.val := fun h=>ha (Fin.ext h.symm)
        simp [hn]
      · simp
    · have hz : pencilCoeffBlock1405 x r.val=0 := by ext j;simp [pencilCoeffBlock1405,hr]
      rw [hz,Matrix.mulVec_zero,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro a _
      have hn:r.val≠a.val := by have:=a.isLt;omega
      simp [hn]
  · by_cases hz:r.val=0
    · rw [if_pos hz]
      simp [hz]
    · rw [if_neg hz]
      have hr:r.val-1<k := by have:=r.isLt;omega
      let s:Fin k:=⟨r.val-1,hr⟩
      rw [Finset.sum_eq_single s]
      · have hs:r.val=s.val+1 := by dsimp [s];omega
        simp only [if_pos hs,pencilCoeffBlock1405,dif_pos hr,Matrix.mulVec,dotProduct]
        rfl
      · intro a _ ha
        have hn:r.val≠a.val+1 := by
          intro h
          apply ha
          apply Fin.ext
          dsimp [s]
          omega
        simp [hn]
      · simp

def pencilShiftFirst1405 (k : ℕ) : Matrix (Fin k) (Fin (k+1)) ℂ :=
  fun i j=>if j.val=i.val+1 then 1 else 0
def pencilShiftSecond1405 (k : ℕ) : Matrix (Fin k) (Fin (k+1)) ℂ :=
  fun i j=>if j.val=i.val then -1 else 0

theorem pencilCoeff_base_injective1405 (k:ℕ) :
    Function.Injective (pencilCoeff1405 (pencilShiftFirst1405 k) (pencilShiftSecond1405 k)).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  let X (r j:ℕ) : ℂ := if h:j<k+1 then pencilCoeffBlock1405 x r ⟨j,h⟩ else 0
  have hExt (r j:ℕ) (hr:k≤r) : X r j=0 := by
    unfold X pencilCoeffBlock1405
    split_ifs <;> first | rfl | omega
  have hEq (r:Fin (k+1)) (i:Fin k) :
      X r.val (i.val+1) + (if r.val=0 then 0 else -X (r.val-1) i.val)=0 := by
    have hh:=congrFun (LinearMap.mem_ker.mp hx) (r,i)
    change (pencilCoeff1405 (pencilShiftFirst1405 k) (pencilShiftSecond1405 k)*ᵥx) (r,i)=0 at hh
    rw [pencilCoeff_row1405] at hh
    have h1 (v:Fin (k+1)→ℂ) :
        (pencilShiftFirst1405 k*ᵥv) i=v (Fin.succ i) := by
      simp only [pencilShiftFirst1405,Matrix.mulVec,dotProduct]
      rw [Finset.sum_eq_single (Fin.succ i)]
      · simp
      · intro j _ hj
        have hn:j.val≠i.val+1 := fun h=>hj (Fin.ext h)
        simp [hn]
      · simp
    have h2 (v:Fin (k+1)→ℂ) :
        (pencilShiftSecond1405 k*ᵥv) i= -v (Fin.castSucc i) := by
      simp only [pencilShiftSecond1405,Matrix.mulVec,dotProduct]
      rw [Finset.sum_eq_single (Fin.castSucc i)]
      · simp
      · intro j _ hj
        have hn:j.val≠i.val := fun h=>hj (Fin.ext h)
        simp [hn]
      · simp
    rw [h1,h2] at hh
    have hi1 : i.val+1<k+1 := by omega
    have hi0 : i.val<k+1 := by omega
    unfold X
    rw [dif_pos hi1,dif_pos hi0]
    exact hh
  have h0 (j:ℕ) (hj:j<k) : X 0 (j+1)=0 := by
    have hh:=hEq ⟨0,by omega⟩ ⟨j,hj⟩
    simpa using hh
  have hs (r:ℕ) (hr:r≤k) (j:ℕ) (hj:j<k) : X (r+1) (j+1)=X r j := by
    by_cases he:r<k
    · have hh:=hEq ⟨r+1,by omega⟩ ⟨j,hj⟩
      simp only [show r+1≠0 by omega,if_false,show r+1-1=r by omega] at hh
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hh)
    · rw [hExt _ _ (by omega),hExt _ _ (by omega)]
  have hzero:=shift_pencil_coefficient_zero1405 k X hExt h0 hs
  funext ⟨r,j⟩
  have hh:=hzero r.val r.isLt j.val (by omega)
  change x (r,j)=0
  unfold X at hh
  rw [dif_pos j.isLt,pencilCoeffBlock1405,dif_pos r.isLt] at hh
  exact hh

#print axioms pencilCoeff_row1405
#print axioms pencilCoeff_base_injective1405
end
end RectangularH3.EvenDivisor
