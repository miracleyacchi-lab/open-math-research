import EchoForestLinear39
import EchoForestCost39

/-! Explicit coefficients for both paired observations and all
off-diagonal first derivatives, over the free labels. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
open scoped Classical
variable {R E K W : Type} {q : ℕ} (B : Frame R E K q) (σ : W → E × K)

def num (r : R) (t : Bool) (k : K) (u : W) :=
  if t then -(window B σ r (B.C k) u)
  else window B σ r (B.C k) u-foot B σ r k u

def extraAt (e : E) (k : K) (u : W) : ℂ := if σ u=(e,k) then 1 else 0

variable [Fintype K]
def cross (r m : R) (t : Bool) (u : W) :=
  ∑ k, (num B σ r t k u/B.value r (.inl (r,t)) k)*B.value m (.inl (r,t)) k

variable [Fintype E] [Fintype W]
    {σ} {g : E → K → ℂ} (hi : Function.Injective σ)
    (off : ∀ y, g (arm σ y).1 (arm σ y).2=0)
include hi off

omit [Fintype E] [Fintype K] in
theorem extraAt_eq (e : E) (k : K) :
    g e k=dot (extraAt σ e k) (pick σ g) := by
  unfold dot
  by_cases ha : ∃ u, σ u=(e,k)
  · obtain ⟨u,hu⟩ := ha
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [extraAt,hu,if_true,one_mul,pick]
    intro z _ ne
    have hn : σ z≠(e,k) := fun g => ne (hi (g.trans hu.symm))
    rw [extraAt,if_neg hn,zero_mul]
  have hv : g e k=0 := off ⟨(e,k),ha⟩
  rw [hv]
  symm
  apply Finset.sum_eq_zero
  intro u _
  rw [extraAt,if_neg (fun t => ha ⟨u,t⟩),zero_mul]

variable [NeZero q]

theorem signal_eq (r : R) (t : Bool) (k : K) :
    B.signal g (.inl (r,t)) k=dot (num B σ r t k) (pick σ g)/B.value r (.inl (r,t)) k := by
  simp only [Frame.signal,Sum.elim_inl,window_eq B hi off,foot_eq B hi off]
  cases t
  · simp only [num,Bool.false_eq_true,if_false,dot,sub_mul,Finset.sum_sub_distrib]
  simp only [num,if_true,dot,neg_mul,Finset.sum_neg_distrib]

theorem cross_eq (r m : R) (t : Bool) :
    ∑ k, B.signal g (.inl (r,t)) k*B.value m (.inl (r,t)) k=
      dot (cross B σ r m t) (pick σ g) := by
  unfold dot cross
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [signal_eq B hi off]
  unfold dot
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

#print axioms extraAt_eq
#print axioms signal_eq
#print axioms cross_eq
end
end RectangularH3.Wide29.Forest39
