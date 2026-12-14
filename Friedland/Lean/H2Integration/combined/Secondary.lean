import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
/- SecondaryArithmetic.lean -/

/-! Paper §§3,4.1–4.3: exact scalar budgets of the combined elimination
and the two nonbalanced path choices. These are the arithmetic parts,
not assertions of the structured Kronecker rank theorem. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryArithmetic

theorem quotient_at_least_three (G a t x : ℕ)
    (ha : 0 < a) (hx : x < a) (hG : G=t*a+x)
    (h : 3*a ≤ G) : 3 ≤ t := by
  by_contra! ht
  interval_cases t <;> omega

/-- The failed balanced high/low ratio, with x=2h+e, yields all
ratio and parity bounds needed by the paper's §3 template. -/
theorem template_bounds (h k n w e : ℕ)
    (hk : 1 ≤ k) (_hw : 1 ≤ w) (he : e ≤ 1)
    (hlarge : 11*k < 3*(2*h+e)) (hn : 11*w < 3*n) :
    h > k ∧ 5*k ≤ 3*h ∧ 2*h ≤ 5*(h-k) ∧
    n > 2*w ∧ 2*n ≤ 5*(n-2*w) ∧ w ≤ n-2*w := by
  have H : 5*k ≤ 3*h := by omega
  exact ⟨by omega,H,by omega,by omega,by omega,by omega⟩

/-- HIGH path counts; the total path length and number of paths agree
with the original balanced parameters x=2h+e and y=k. -/
theorem high_counts (t h k e : ℤ) :
    h+e+(h+k)=2*h+e+k ∧
    h*(t+2)+e*(t+1)+(h+k)*t=t*(2*h+e+k)+(2*h+e) := by
  constructor <;> ring

/-- LOW path counts with w=2h+e and z=k. -/
theorem low_counts (t h k e : ℤ) :
    (h+k)+e+h=2*h+e+k ∧
    (h+k)*(t+1)+e*t+h*(t-1)=t*(2*h+e+k)+k := by
  constructor <;> ring

/-- Both unbalanced choices have the same signed secondary dimension
defect as the corresponding balanced pair (after swapping the axes in LOW). -/
theorem secondary_defect (h k n w e : ℤ) :
    (h+k)*n-(h*n+2*h*w+e*w)=k*n-(2*h+e)*w := by ring

/-- The §3 combined rank identity, in signed arithmetic so no
truncated subtraction obscures the dimension calculation. -/
theorem primary_rank_identity (h k n w : ℤ) :
    2*h*w+k*n+min (h*(n-2*w)) ((h-k)*n) =
      min ((h+k)*n) (h*(n+2*w)) := by
  by_cases hh : h*(n-2*w) ≤ (h-k)*n
  · have H : (h+k)*n ≤ h*(n+2*w) := by nlinarith only [hh]
    rw [min_eq_left hh,min_eq_left H]
    ring
  · have hh' : (h-k)*n ≤ h*(n-2*w) := le_of_lt (lt_of_not_ge hh)
    have H : h*(n+2*w) ≤ (h+k)*n := by nlinarith only [hh']
    rw [min_eq_right hh',min_eq_right H]
    ring

/-- The image dimension of the contraction after the primary equations. -/
theorem contraction_dimension (h f N n κ : ℤ)
    (hκ : κ=h*N-f*n) :
    κ-max 0 ((h-1)*N-f*n)=min κ N := by
  have he : (h-1)*N-f*n=κ-N := by nlinarith only [hκ]
  rw [he]
  by_cases H : κ ≤ N
  · rw [max_eq_left (sub_nonpos.mpr H),min_eq_left H,sub_zero]
  · have H' : N ≤ κ := le_of_lt (lt_of_not_ge H)
    rw [max_eq_right (sub_nonneg.mpr H'),min_eq_right H']
    ring

#print axioms quotient_at_least_three
#print axioms template_bounds
#print axioms high_counts
#print axioms low_counts
#print axioms secondary_defect
#print axioms primary_rank_identity
#print axioms contraction_dimension
end ResearchVerification.Friedland.RectH2.SecondaryArithmetic

end

section
/- Contraction.lean -/

/-! Unbalanced-chain §3. The two rank inputs concern the same point in
parameter space. This proves the linear algebra after choosing that point. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open LinearMap Module
variable {F E Y Z : Type} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

omit [FiniteDimensional F E] in
theorem kernel_on (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) :
    finrank F (ker (C.domRestrict (ker A))) = finrank F (ker A ⊓ ker C : Submodule F E) := by
  have he : (ker (C.domRestrict (ker A))).map (ker A).subtype =
      (ker A ⊓ ker C : Submodule F E) := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · rintro ⟨hv,hc⟩
      exact ⟨⟨v,hv⟩,hc,rfl⟩
  rw [← he,Submodule.finrank_map_subtype_eq]

theorem rank_pair (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) :
    finrank F (range (A.prod C)) =
      finrank F (range A) + finrank F (range (C.domRestrict (ker A))) := by
  have h := finrank_range_add_finrank_ker (A.prod C)
  have ha := finrank_range_add_finrank_ker A
  have hc := finrank_range_add_finrank_ker (C.domRestrict (ker A))
  rw [ker_prod] at h
  rw [kernel_on] at hc
  omega

/-- In the odd case, restriction to cX=0 measures exactly the kernel
lost by the middle equations. Both dimension assumptions are explicit. -/
theorem contraction (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (κ N : ℕ)
    (ha : finrank F (ker A)=κ)
    (he : finrank F (ker (A.domRestrict (ker C)))=κ-N) :
    finrank F (range (C.domRestrict (ker A))) = min κ N := by
  have hc := finrank_range_add_finrank_ker (C.domRestrict (ker A))
  rw [kernel_on,inf_comm] at he
  rw [kernel_on] at hc
  omega

theorem gain (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (w : ℕ)
    (he : finrank F (ker (A.domRestrict (ker C)))=finrank F (ker A)-w) :
    finrank F (range (A.prod C)) = min (finrank F E) (finrank F (range A)+w) := by
  rw [rank_pair,contraction A C _ w rfl he]
  have ha := finrank_range_add_finrank_ker A
  omega
#print axioms rank_pair
#print axioms contraction
#print axioms gain
end ResearchVerification.Friedland.RectH2.SecondaryPencil

end

section
/- MiddleChoice.lean -/
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open LinearMap Module
variable {F E Y Z : Type} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  (H : Type) [AddCommGroup H] [Module F H] [FiniteDimensional F H]

/-- Choose the short output coefficients on the actual range of the
contraction, extending them arbitrarily outside that range. -/
theorem postselect (C : E →ₗ[F] Z) :
    ∃ D : Z →ₗ[F] H, finrank F (range (D.comp C)) =
      min (finrank F (range C)) (finrank F H) := by
  rcases le_total (finrank F (range C)) (finrank F H) with h|h
  · obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
    obtain ⟨D,hd⟩ := f.exists_extend
    have hr : range (D.comp C) = range f := by
      rw [← hd,range_comp,range_comp,(range C).range_subtype]
    exact ⟨D,by rw [hr,finrank_range_of_inj hf,min_eq_left h]⟩
  · obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
    let e := (range C).subtype.comp f
    obtain ⟨D,hd⟩ := e.exists_leftInverse_of_injective
      (ker_eq_bot.mpr ((range C).subtype_injective.comp hf))
    have hs : Function.Surjective (D.comp C) := by
      intro y
      obtain ⟨v,hv⟩ := (f y).property
      refine ⟨v,?_⟩
      rw [comp_apply,hv]
      exact DFunLike.congr_fun hd y
    refine ⟨D,?_⟩
    rw [range_eq_top.mpr hs,finrank_top,min_eq_right h]

/-- §3's odd middle row. The two input ranks are simultaneous. The
output D is a single linear map on the unrestricted ambient space. -/
theorem middle_choice (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (κ N : ℕ)
    (ha : finrank F (ker A)=κ)
    (he : finrank F (ker (A.domRestrict (ker C)))=κ-N)
    (hw : finrank F H ≤ N) :
    ∃ D : Z →ₗ[F] H, finrank F (range (A.prod (D.comp C))) =
      min (finrank F E) (finrank F (range A)+finrank F H) := by
  obtain ⟨D,hd⟩ := postselect H (C.domRestrict (ker A))
  have h := finrank_range_add_finrank_ker A
  rw [contraction A C κ N ha he] at hd
  refine ⟨D,?_⟩
  rw [rank_pair]
  change finrank F (range A) + finrank F (range (D.comp (C.domRestrict (ker A)))) = _
  rw [hd]
  omega
#print axioms postselect
#print axioms middle_choice
end ResearchVerification.Friedland.RectH2.SecondaryPencil

end

section
/- HighLow.lean -/

/-! Unbalanced-chain manuscript §§4.1–4.2. The rows and columns in LOW
are the swapped indices of the reduced array. No rank premise is used.
The right coefficients include their transpose in these formulas. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open Matrix Finset
variable {H K N W R : Type} [Fintype K] [Fintype N] [Semiring R]
set_option maxHeartbeats 1000000

def atIndex {E : Type} [Zero E] (k : ℕ) (A : E) : ℕ → E :=
  fun i => if i=k then A else 0

def diagSum (d : ℕ) (P : ℕ → Matrix H K R) (X : Matrix K N R)
    (D : ℕ → Matrix N W R) : Matrix H W R :=
  ∑ i ∈ range (d+1), P i * X * D (d-i)

variable (P₀ P₁ P₂ : Matrix H K R) (X : Matrix K N R)
  (D₀ D₁ D₂ : Matrix N W R)

theorem add_left (d : ℕ) (P Q : ℕ → Matrix H K R) (Y : Matrix K N R)
    (D : ℕ → Matrix N W R) :
    diagSum d (P+Q) Y D = diagSum d P Y D + diagSum d Q Y D := by
  simp only [diagSum,Pi.add_apply,Matrix.add_mul,Finset.sum_add_distrib]

theorem one_index (d j : ℕ) (P : Matrix H K R) (Y : Matrix K N R)
    (D : ℕ → Matrix N W R) :
    diagSum d (atIndex j P) Y D = if j≤d then P * Y * D (d-j) else 0 := by
  unfold diagSum
  by_cases hj : j≤d
  · rw [if_pos hj, Finset.sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [atIndex]
    · intro i _ hi
      simp [atIndex,hi]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    simp [atIndex,show i≠j by omega]

def high (P₀ P₁ P₂ : Matrix H K R) :=
  atIndex 3 P₀ + atIndex 4 P₁ + atIndex 1 P₂

def low (P₀ P₁ P₂ : Matrix H K R) :=
  atIndex 2 P₀ + atIndex 1 P₁ + atIndex 0 P₂

theorem high_long (t : ℕ) (ht : 3≤t) :
    diagSum (t+1) (high P₀ P₁ P₂) X
      (atIndex (t-2) D₀ + atIndex (t-3) D₁ + atIndex t D₂) =
      P₀*X*D₀ + P₁*X*D₁ + P₂*X*D₂ := by
  simp only [high,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem high_short (t : ℕ) (ht : 3≤t) :
    diagSum t (high P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₀ ∧
    diagSum (t+1) (high P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₁ := by
  simp only [high,add_left,one_index,Pi.add_apply]
  by_cases h : 4≤t <;> simp (disch := omega) only [atIndex,if_pos,if_neg] <;> simp

theorem low_long (t : ℕ) (ht : 3≤t) :
    diagSum (t-1) (low P₀ P₁ P₂) X
      (atIndex (t-3) D₀ + atIndex (t-2) D₁ + atIndex (t-1) D₂) =
      P₀*X*D₀ + P₁*X*D₁ + P₂*X*D₂ := by
  simp only [low,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem low_short (t : ℕ) (ht : 3≤t) :
    diagSum (t-1) (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = P₂*X*D₀ ∧
    diagSum t (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) =
      P₁*X*D₀ + P₂*X*D₁ := by
  simp only [low,add_left,one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp

theorem middle (t : ℕ) (ht : 3≤t) :
    diagSum t (atIndex t P₂) X
      (atIndex (t-1) D₀ + atIndex t D₁ + atIndex 0 D₂) = P₂*X*D₂ := by
  simp only [one_index,Pi.add_apply]
  simp (disch := omega) only [atIndex,if_pos,if_neg]
  simp
/-- The P₁ term in LOW factors through the first short equation;
the kernel is exactly the kernel for the two prescribed short outputs. -/
theorem low_eliminate [Fintype H] (t : ℕ) (ht : 3≤t) (L : Matrix H H R)
    (hf : P₁=L*P₂) :
    (diagSum (t-1) (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = 0 ∧
     diagSum t (low P₀ P₁ P₂) X (atIndex (t-1) D₀ + atIndex t D₁) = 0) ↔
    P₂*X*D₀=0 ∧ P₂*X*D₁=0 := by
  obtain ⟨h₁,h₂⟩ := low_short P₀ P₁ P₂ X D₀ D₁ t ht
  rw [h₁,h₂,hf]
  apply and_congr_right
  intro h
  rw [Matrix.mul_assoc L P₂ X,Matrix.mul_assoc L (P₂*X) D₀,h,Matrix.mul_zero,zero_add]

#print axioms low_eliminate
#print axioms high_long
#print axioms high_short
#print axioms low_long
#print axioms low_short
#print axioms middle
end ResearchVerification.Friedland.RectH2.SecondaryPencil

end
