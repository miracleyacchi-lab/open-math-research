import BinLock28

/-! Explicit fixed-slope opposite radial chart: a consecutive power chain and
two labels for every remaining column, not a generic-position assumption. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators Classical
variable {k s m : ℕ} {P : Type*}

abbrev Middle (k s : ℕ) := Fin (k+1) ⊕ Fin s
abbrev Labels (k s : ℕ) := Fin (k+2) ⊕ Fin 2 × Fin s

def axis (p q : P) : ℂ := if q=p then 1 else 0

theorem eval_axis [Fintype P] (p : P) (v : P → ℂ) : read (axis p) v=v p := by
  simp [read,axis]

theorem axis_eval [Fintype P] (p : P) (v : P → ℂ) : read v (axis p)=v p := by
  simp [read,axis]

variable (e : Middle k s ≃ P) (d : Labels k s ≃ Fin m) (t : Fin m → ℂ)
def piv (j : Fin k) := e (.inl j.succ)
def low (j : Fin k) := e (.inl j.castSucc)
def base : Projection P k := fun a j =>
  if a=0 then axis (piv e j) else -axis (low e j)
def chain (x : ℂ) (p : P) := (e.symm p).elim (fun j => x ^ j.val) (fun _ => 0)
def middle0 (i : Fin m) : P → ℂ :=
  (d.symm i).elim (fun _ => chain e (t i)) (fun z => axis (e (.inr z.2)))
def column (Q : Projection P k) (x : ℂ) (j : Fin k) (p : P) :=
  Q 0 j p+x*Q 1 j p
def block (π : Fin k → P) (Q : Projection P k) (x : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun j h => column Q x j (π h)

theorem chain_piv (x : ℂ) (j : Fin k) :
    chain e x (piv e j) = x * chain e x (low e j) := by
  simp [chain,piv,low,pow_succ,mul_comm]

theorem middle_piv (i : Fin m) (j : Fin k) :
    middle0 e d t i (piv e j) = t i * middle0 e d t i (low e j) := by
  unfold middle0
  cases d.symm i with
  | inl _ => exact chain_piv e (t i) j
  | inr z => simp [axis,piv,low]

theorem base_axis (j h : Fin k) :
    base e 0 j (piv e h) = if j=h then 1 else 0 := by
  simp [base,piv,axis,eq_comm]

theorem base_block (x : ℂ) (j h : Fin k) (hj : j≤h) :
    block (piv e) (base e) x j h = if j=h then 1 else 0 := by
  have hn : h.succ ≠ j.castSucc := by
    intro he
    have hc : h.val+1=j.val := congrArg Fin.val he
    omega
  rw [block,Matrix.of_apply,column,base_axis]
  simp [base,piv,low,axis,hn]

theorem base_det (x : ℂ) : (block (piv e) (base e) x).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun j _ => by rw [base_block e _ _ _ le_rfl,if_pos rfl]
  intro j h hj
  change j<h at hj
  rw [base_block e _ _ _ hj.le,if_neg hj.ne]

theorem middle_ann [Fintype P] (i : Fin m) (j : Fin k) :
    read (middle0 e d t i) (column (base e) (t i) j)=0 := by
  have he (v : P → ℂ) : read v (column (base e) (t i) j)=v (piv e j)-t i*v (low e j) := by
    rw [←axis_eval (piv e j) v,←axis_eval (low e j) v]
    simp only [read,column,base,if_true,show (1:Fin 2)≠0 by decide,if_false,Pi.neg_apply,
      mul_add,Finset.sum_add_distrib,Finset.mul_sum,sub_eq_add_neg,←Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  rw [he,middle_piv,sub_self]

#print axioms base_det
#print axioms middle_ann
end
end RectangularH3.Four.Bins.Shape.Opposite
