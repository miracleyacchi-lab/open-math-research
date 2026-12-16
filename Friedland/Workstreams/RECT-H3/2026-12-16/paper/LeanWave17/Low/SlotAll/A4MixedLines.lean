import A4MixedData

namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def weighted (lam f : OneTail T → ℂ) (p : OneTail T) := lam p * f p
def regular (u : Fin 2) (i₀ : T) (f : OneTail T → ℂ) : Prop :=
  ∀ i, f (cell 0 0 i) + f (cell 0 1 i) + (if u=1 ∧ i=i₀ then f extra else 0) = 0

def donors (f : OneTail T → ℂ) : Prop := ∀ d i, f (cell 1 d i) = 0

theorem line (u w : Fin 2) (i i₀ : T) (f : OneTail T → ℂ) :
    markFirst (mask g u (values w i₀)) (some (cell u w i)) f =
    f (cell 0 0 i) + f (cell 0 1 i) + (if u=1 ∧ i=i₀ then f extra else 0) := by
  unfold markFirst
  rw [mask_some,if_pos (show g (cell u w i)=u from rfl)]
  change sharedDot (row w i₀ (.inl (u,w,i))) f = _
  simp only [row,Sum.elim_inl,if_neg (Ne.symm (flip_ne w))]
  by_cases h : u=1 ∧ i=i₀ <;>
    simp [h,sharedDot,pAxis,add_mul,ite_mul,Finset.sum_add_distrib]

omit [DecidableEq T] in
theorem as_weighted (v : SharedVar (OneTail T) → ℂ) (i : Option (OneTail T))
    (lam f : OneTail T → ℂ) : markSecond v lam i f = markFirst v i (weighted lam f) := by
  simp [markSecond,markFirst,sharedDot,weighted,mul_assoc,mul_comm,mul_left_comm]

theorem ordinary (w : Fin 2) (i₀ : T) (f : Fin 2 × OneTail T → ℂ) (lam : OneTail T → ℂ)
    (h₀ : ∀ d i, tag (pick d i)=w → markFirst (mask g d (values w i₀)) i
      (mix weight (pick d i) f) = 0)
    (h₁ : ∀ d i, tag (pick d i)=w → markSecond (mask g d (values w i₀)) lam i
      (mix weight (pick d i) f) = 0) (u : Fin 2) :
    regular u i₀ (col f u) ∧ regular u i₀ (weighted lam (col f u)) := by
  constructor
  · intro i
    have h := h₀ u (some (cell u w i)) rfl
    rwa [mix_cell,line] at h
  · intro i
    have h := h₁ u (some (cell u w i)) rfl
    rwa [mix_cell,as_weighted,line] at h

theorem donated (w : Fin 2) (i₀ : T) (f : Fin 2 × OneTail T → ℂ)
    (s : Option (OneTail T) → ℂ) (hs : Function.Injective s)
    (h₂ : ∀ d i, tag (pick d i)=w → markThird (mask g d (values w i₀)) s i
      (mix weight (pick d i) f) = 0) (u : Fin 2) : donors (col f u) := by
  intro d
  let s' := s ∘ keep (T:=T) (U:=Unit)
  have hs' : Function.Injective s' := hs.comp keep_inj
  refine Packing.cauchy_kernel (fun j : T => s' (some (d,flip w,j)))
      (fun i : T => -s' (some (u,w,i))) ?_ ?_ ?_ le_rfl (fun j => col f u (cell 1 d j)) ?_
  · intro i j h
    exact congrArg (fun p : Quad T => p.2.2) (Option.some.inj (hs' h))
  · intro i j h
    exact congrArg (fun p : Quad T => p.2.2) (Option.some.inj (hs' (neg_injective h)))
  · intro i j
    rw [add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (fun e => flip_ne w
      (congrArg (fun p : Quad T => p.2.1) (Option.some.inj (hs' e))))
  · intro i
    have h := h₂ d (some (cell u w i)) rfl
    rw [mix_cell,transfer,q_transfer] at h
    exact h

omit [Fintype T] in
theorem ordinary_kill (u : Fin 2) (i₀ : T) (f lam : OneTail T → ℂ)
    (hl : Function.Injective lam) (h : regular u i₀ f ∧ regular u i₀ (weighted lam f))
    (i : T) (ht : u≠1 ∨ i≠i₀ ∨ f extra=0) :
    f (cell 0 0 i)=0 ∧ f (cell 0 1 i)=0 := by
  have hne : lam (cell 0 0 i) ≠ lam (cell 0 1 i) := fun e =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun p : Quad T => p.2.1) (Sum.inl.inj (hl e)))
  apply pair_kernel hne
  · rcases ht with ht | ht | ht <;> simpa [ht] using h.1 i
  · rcases ht with ht | ht | ht <;> simpa [weighted,ht] using h.2 i

omit [Fintype T] in
theorem close (u : Fin 2) (i₀ : T) (f lam : OneTail T → ℂ)
    (hl : Function.Injective lam) (h : regular u i₀ f ∧ regular u i₀ (weighted lam f))
    (hq : donors f) (ht : f extra=0) : f=0 := by
  funext p
  rcases p with ⟨a,b,i⟩|⟨⟩
  · have hp := ordinary_kill u i₀ f lam hl h i (Or.inr (Or.inr ht))
    fin_cases a
    · fin_cases b
      · exact hp.1
      · exact hp.2
    · exact hq b i
  · exact ht

#print axioms donated
#print axioms close
end
end RectangularH3.OneSided.Twin.Mixed
