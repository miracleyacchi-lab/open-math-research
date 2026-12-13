import VariableWidth
namespace ResearchVerification.Friedland.RectH2.PoleCompression.Twin
open Matrix Module WeightedMoments AlignedSingleProduct
noncomputable section
set_option maxHeartbeats 2200000
variable {a g u d k x : ℕ}

abbrev Rows (a u x k : ℕ) := (Fin a × Fin u) ⊕ ((Fin x × Fin k) ⊕ (Fin x × Fin k))

def diff (c : Fin u → Fin d) (f h : Fin k → Fin u) (t : Fin k → Fin d)
    (V : Fin d → ℂ) (j : Fin k) := V (t j)-V (c (f j))-V (c (h j))

theorem independence (c : Fin u → Fin d) (f h : Fin k → Fin u) (t : Fin k → Fin d)
    (p q : Fin x → Fin a) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j,p i≠q j)
    (T : Matrix (Rows a u x k) (Fin a × Fin d) ℂ)
    (hc : ∀ i b j v,T (.inl (i,b)) (j,c v) = if i=j ∧ b=v then 1 else 0)
    (h₀ : ∀ i b v j,diff c f h t (fun l => T (.inl (i,b)) (v,l)) j = 0)
    (h₁ : ∀ i b v j,diff c f h t (fun l => T (.inr (.inl (i,b))) (v,l)) j =
      if b=j then (if p i=v then 1 else 0)+(if q i=v then 1 else 0) else 0)
    (h₂ : ∀ i b v j,diff c f h t (fun l => T (.inr (.inr (i,b))) (v,l)) j =
      if b=j then (if p i=v then 1 else 0)+(if q i=v then 2 else 0) else 0) :
    LinearIndependent ℂ T.row := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have e (v : Fin a) (l : Fin d) : ∑ r,w r*T r (v,l) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,Pi.zero_apply] using
      congrFun hw (v,l)
  have ed (v : Fin a) (j : Fin k) :
      ∑ r,w r * diff c f h t (fun l => T r (v,l)) j=0 := by
    simp only [diff,mul_sub,Finset.sum_sub_distrib,e,sub_zero]
  have wk (i : Fin x) (j : Fin k) :
      w (.inr (.inl (i,j)))=0 ∧ w (.inr (.inr (i,j)))=0 := by
    have e₁ := ed (p i) j
    have e₂ := ed (q i) j
    have he : ∀ m n,q m≠p n := fun m n => (hpq n m).symm
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,h₀,h₁,h₂,hp.eq_iff,hq.eq_iff,
      hpq,he,if_false,mul_zero,Finset.sum_const_zero,zero_add,add_zero,mul_ite,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one] at e₁ e₂
    constructor
    · linear_combination 2*e₁ - e₂
    · linear_combination e₂-e₁
  rintro (⟨i,b⟩|⟨i,b⟩|⟨i,b⟩)
  · have hleft (m n) := (wk m n).1
    have hright (m n) := (wk m n).2
    have ht := e i (c b)
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,hleft,hright,zero_mul,
      Finset.sum_const_zero,add_zero,hc,ite_and,mul_ite,mul_one,mul_zero] at ht
    simpa using ht
  · exact (wk i b).1
  · exact (wk i b).2
end
end ResearchVerification.Friedland.RectH2.PoleCompression.Twin
