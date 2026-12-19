import PacketQuotient

open Matrix RectangularH3.Packet

namespace BraidCoordinateQuotientAudit
noncomputable section

def takeBy {α : Type*} [DecidableEq α] (e : Fin s ↪ α) : Matrix (Fin s) α ℂ :=
  Matrix.of fun i j => if j=e i then 1 else 0

theorem takeBy_mulVec {α : Type*} [DecidableEq α] [Fintype α]
    (e : Fin s ↪ α) (v : α → ℂ) (i : Fin s) :
    ((takeBy e).mulVec v) i = v (e i) := by
  simp [takeBy,Matrix.mulVec_apply_eq_sum,ite_mul]

theorem takeBy_surj {α : Type*} [DecidableEq α] [Fintype α] (e : Fin s ↪ α) :
    Function.Surjective (takeBy e).mulVec := by
  intro w
  refine ⟨Function.extend e w (fun _ => 0),funext fun i => ?_⟩
  rw [takeBy_mulVec]
  exact e.injective.extend_apply _ _ _

def leftIdx (s t : ℕ) : Fin s ↪ Fin (s+t) :=
  ⟨Fin.castAdd t,Fin.castAdd_injective s t⟩

def tailIdx (s t : ℕ) : Fin t ↪ Fin (s+t) :=
  ⟨Fin.natAdd s,fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def coordHead (s t : ℕ) : Matrix (Fin s) (Fin (s+t)) ℂ := takeBy (leftIdx s t)
def coordProj (s t : ℕ) : Matrix (Fin (s+t)) (Fin t) ℂ := (takeBy (tailIdx s t))ᵀ

theorem left_ne_tail (i : Fin s) (j : Fin t) : leftIdx s t i ≠ tailIdx s t j := by
  intro h
  have h' := congrArg Fin.val h
  change i.val=s+j.val at h'
  have hlt := i.isLt
  omega

theorem coordHead_kill (s t : ℕ) : coordHead s t*coordProj s t=0 := by
  ext i j
  change ((takeBy (leftIdx s t)).mulVec ((coordProj s t).col j)) i=0
  rw [takeBy_mulVec]
  simp [coordProj,takeBy,left_ne_tail]

theorem coordProj_lift (s t : ℕ) : takeBy (tailIdx s t)*coordProj s t=1 := by
  ext i j
  change ((takeBy (tailIdx s t)).mulVec ((coordProj s t).col j)) i=(1 : Matrix (Fin t) (Fin t) ℂ) i j
  rw [takeBy_mulVec]
  simp [coordProj,takeBy,Matrix.one_apply, (tailIdx s t).injective.eq_iff]

theorem coord_split_matrix (s t : ℕ) :
    (coordHead s t)ᵀ*coordHead s t+coordProj s t*takeBy (tailIdx s t)=1 := by
  ext i j
  refine Fin.addCases (m:=s) (n:=t) (motive:=fun i =>
    ((coordHead s t)ᵀ*coordHead s t+coordProj s t*takeBy (tailIdx s t)) i j=(1 : Matrix _ _ ℂ) i j)
    ?_ ?_ i
  · intro u
    have hv (l : Fin t) : leftIdx s t u≠tailIdx s t l := left_ne_tail u l
    have hIdx (l : Fin s) : leftIdx s t u=leftIdx s t l ↔ u=l := (leftIdx s t).injective.eq_iff
    change ((coordHead s t)ᵀ*coordHead s t+coordProj s t*takeBy (tailIdx s t))
      (leftIdx s t u) j=_
    simp [coordHead,coordProj,takeBy,Matrix.mul_apply,Matrix.one_apply,hv,hIdx,eq_comm]
    have he (l : Fin _) : (if j=leftIdx s t l then if u=l then (1:ℂ) else 0 else 0) =
        if l=u then if j=leftIdx s t u then 1 else 0 else 0 := by
      by_cases h : l=u
      · subst l
        simp only [if_true]
      · simp [h,Ne.symm h]
    simp_rw [he]
    simp [leftIdx]
    rfl
  · intro u
    have hv (l : Fin s) : tailIdx s t u≠leftIdx s t l := (left_ne_tail l u).symm
    have hIdx (l : Fin t) : tailIdx s t u=tailIdx s t l ↔ u=l := (tailIdx s t).injective.eq_iff
    change ((coordHead s t)ᵀ*coordHead s t+coordProj s t*takeBy (tailIdx s t))
      (tailIdx s t u) j=_
    simp [coordHead,coordProj,takeBy,Matrix.mul_apply,Matrix.one_apply,hv,hIdx,eq_comm]
    have he (l : Fin _) : (if j=tailIdx s t l then if u=l then (1:ℂ) else 0 else 0) =
        if l=u then if j=tailIdx s t u then 1 else 0 else 0 := by
      by_cases h : l=u
      · subst l
        simp only [if_true]
      · simp [h,Ne.symm h]
    simp_rw [he]
    simp [tailIdx]
    rfl

/-- The 40-coordinate quote is the actual quotient of owner 0's head. -/
theorem representative_middle_quotient :
    QuotientSplit (coordHead 60 40) (coordProj 60 40) :=
  ⟨coordHead_kill _ _,⟨_,coordProj_lift _ _⟩,⟨_,_,coord_split_matrix _ _⟩⟩

def successorRows : Matrix (Fin 60) (Fin 100) ℂ := takeBy (tailIdx 40 60)

theorem successorRows_surj : Function.Surjective successorRows.mulVec :=
  takeBy_surj (tailIdx 40 60)

theorem successorRows_project : farRank (successorRows*coordProj 60 40) := by
  intro _
  let L := takeBy (tailIdx 20 40)
  refine ⟨L,?_⟩
  have hL : L*successorRows=(coordProj 60 40)ᵀ := by
    ext i j
    change ((takeBy (tailIdx 20 40)).mulVec (successorRows.col j)) i=_
    rw [takeBy_mulVec]
    have hi : tailIdx 40 60 (tailIdx 20 40 i)=tailIdx 60 40 i := by
      apply Fin.ext
      change 40+(20+i.val)=60+i.val
      omega
    simp [successorRows,takeBy,coordProj,hi]
  rw [←Matrix.mul_assoc,hL]
  exact coordProj_lift _ _

#print axioms representative_middle_quotient
#print axioms successorRows_project
end
end BraidCoordinateQuotientAudit
