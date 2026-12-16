import OppModel28

/-! At the model, radial rows plus the k first-arm pivots are a basis. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open scoped BigOperators
variable {k s m : ℕ} {P : Type*} [Fintype P]
variable (e : Middle k s ≃ P) (d : Labels k s ≃ Fin m) (t : Fin m → ℂ)

theorem chain_eval (x : ℂ) (f : P → ℂ) :
    read (chain e x) f = ∑ j : Fin (k+1), x^j.val*f (e (.inl j)) := by
  rw [read,←Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [chain]

theorem vanishing_chain (hi : Function.Injective t)
    (f h : P → ℂ) (hf : ∀ j, f (piv e j)=0)
    (hv : ∀ i, read (middle0 e d t i) f+t i*read (middle0 e d t i) h=0) :
    f (e (.inl 0))=0 ∧ ∀ j, h (e (.inl j))=0 := by
  let x : Fin (k+2) → ℂ := fun j => t (d (.inl j))
  have hx : Function.Injective x := hi.comp (d.injective.comp Sum.inl_injective)
  let v : Fin (k+2) → ℂ := Fin.cons (f (e (.inl 0))) (fun j => h (e (.inl j)))
  have vz : v=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx
    intro j
    have he := hv (d (.inl j))
    simp only [middle0,Equiv.symm_apply_apply,Sum.elim_inl,chain_eval] at he
    have hf' : (∑ i : Fin (k+1), x j ^ i.val * f (e (.inl i))) = f (e (.inl 0)) := by
      rw [Fin.sum_univ_succ]
      have hs (i : Fin k) : f (e (.inl i.succ))=0 := hf i
      simp [hs]
    change (∑ i : Fin (k+1), x j ^ i.val * f (e (.inl i))) +
      x j * (∑ i : Fin (k+1), x j ^ i.val * h (e (.inl i))) = 0 at he
    rw [hf',Finset.mul_sum] at he
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
      pow_succ']
    simpa only [mul_assoc] using he
  exact ⟨by simpa only [v,Fin.cons_zero,Pi.zero_apply] using congrFun vz 0,
    fun j => by simpa only [v,Fin.cons_succ,Pi.zero_apply] using congrFun vz j.succ⟩

theorem vanishing_extra (hi : Function.Injective t) (f h : P → ℂ)
    (hv : ∀ i, read (middle0 e d t i) f+t i*read (middle0 e d t i) h=0)
    (j : Fin s) : f (e (.inr j))=0 ∧ h (e (.inr j))=0 := by
  have ha (a : Fin 2) : f (e (.inr j)) + t (d (.inr (a,j))) * h (e (.inr j))=0 := by
    simpa only [middle0,Equiv.symm_apply_apply,Sum.elim_inr,eval_axis] using hv (d (.inr (a,j)))
  have hn : t (d (.inr (0,j))) ≠ t (d (.inr (1,j))) := by simp [hi.eq_iff]
  have hm : (t (d (.inr (0,j)))-t (d (.inr (1,j)))) * h (e (.inr j))=0 := by
    linear_combination ha 0 - ha 1
  have hh := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)
  exact ⟨by simpa [hh] using ha 0,hh⟩

def Locked (π : Fin k → P) (Y : Fin m → P → ℂ) : Prop :=
  ∀ f h : P → ℂ,
    (∀ j, f (π j)=0) → (∀ i, read (Y i) f+t i*read (Y i) h=0) → f=0 ∧ h=0

theorem model_locked (hi : Function.Injective t) :
    Locked t (piv e) (middle0 e d t) := by
  intro f h hf hv
  obtain ⟨hf₀,hh⟩ := vanishing_chain e d t hi f h hf hv
  have hu := vanishing_extra e d t hi f h hv
  constructor
  · funext p
    obtain ⟨j|j,rfl⟩ := e.surjective p
    · cases j using Fin.cases with
      | zero => exact hf₀
      | succ j => exact hf j
    · exact (hu j).1
  · funext p
    obtain ⟨j|j,rfl⟩ := e.surjective p
    · exact hh j
    · exact (hu j).2

#print axioms vanishing_chain
#print axioms model_locked
end
end RectangularH3.Four.Bins.Shape.Opposite
