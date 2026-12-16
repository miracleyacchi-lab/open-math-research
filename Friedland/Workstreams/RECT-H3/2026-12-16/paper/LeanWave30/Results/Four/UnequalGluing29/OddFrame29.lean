import OddSystem29

/-! Extend one directional slot test to the ambient third space,
retaining the equation that the opposite third vectors are in the kernel. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {l m n c : ℕ} {P : Type*} [Fintype P]
variable (t : Fin m → ℂ) (T : Fin n → ℂ) (Z : Fin m → Fin c → ℂ)
    (W : Fin n → Fin c → ℂ) (u : ℕ) (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)

def Complete : Prop :=
  ∀ (f g : Fin c → P → ℂ) (A : Fin m → P → ℂ),
    (∀ r i, read (Y i) (f r)+T i*read (Y i) (g r)=0) →
    (∀ i, sample (Z i) (y i) f=0) →
    (∀ i, sample (Z i) (y i) g=0) →
    (∀ i j, diff u (t j) (t i) * sample (Z i) (y j) f = read (y j) (A i)) →
    (∀ i p, sample (W i) p f=0 ∧ sample (W i) p g=0) →
    f=0 ∧ g=0 ∧ A=0

theorem sample_axis (i : Fin c) (p : P → ℂ) (f : Fin c → P → ℂ) :
    sample (axis i) p f=read p (f i) := eval_axis i (fun r => read p (f r))

def push (d : (Fin n ⊕ Fin l) ≃ Fin c) (x : Fin l → ℂ) : Fin c → ℂ :=
  (Sum.elim (fun _ => 0) x) ∘ d.symm

theorem pushed (d : (Fin n ⊕ Fin l) ≃ Fin c) (x : Fin l → ℂ)
    (p : P → ℂ) (f : Fin c → P → ℂ) :
    sample (push d x) p f=sample x p (fun r => f (d (.inr r))) := by
  rw [sample,←Equiv.sum_comp d,Fintype.sum_sum_type]
  simp [push,sample]

theorem ambient (z : Fin m → Fin l → ℂ) (h : Dual t T z u y Y) (hc : c=n+l) :
    ∃ (Z : Fin m → Fin c → ℂ) (W : Fin n → Fin c → ℂ), Complete t T Z W u y Y := by
  classical
  let d : (Fin n ⊕ Fin l) ≃ Fin c := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun i => push d (z i),fun i => axis (d (.inl i)),?_⟩
  intro f g A hr hf hg ha hw
  have rem := h (fun r => f (d (.inr r))) (fun r => g (d (.inr r))) A
    (fun r => hr _) (fun i => (pushed d (z i) _ _).symm.trans (hf i))
    (fun i => (pushed d (z i) _ _).symm.trans (hg i)) (fun i j => by rw [←pushed,ha])
  have kill (F : Fin c → P → ℂ) (h₁ : (fun r => F (d (.inr r)))=0)
      (h₀ : ∀ i p, sample (axis (d (.inl i))) p F=0) : F=0 := by
    funext a
    obtain ⟨i|r,rfl⟩ := d.surjective a
    · funext q
      exact (eval_axis q _).symm.trans ((sample_axis _ _ _).symm.trans (h₀ i (axis q)))
    · exact congrFun h₁ r
  exact ⟨kill f rem.1 (fun i p => (hw i p).1),
    kill g rem.2.1 (fun i p => (hw i p).2),rem.2.2⟩

#print axioms ambient
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
