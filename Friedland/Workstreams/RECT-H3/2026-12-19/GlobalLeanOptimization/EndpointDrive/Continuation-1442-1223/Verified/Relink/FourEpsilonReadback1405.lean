import FourMarkedFrameCore1405
import FourMarkRoster1405
import ContactColumns
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

abbrev PaperTestRows1405 (D m:ℕ):= (Fin 2 ⊕ Fin D)×Fin m

/-- Actual quotient P sends the original initial rows and marked rows,
with the paper's exact powers of ε. -/
def paperPhysicalP1405 {e D k:ℕ} {W:Fin D→ℕ}
    (C₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (eps:ℂ) : Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ :=
  fun r hx=>match hx.2 with
  | .inl s=>C₀ hx.1 s r
  | .inr ⟨j,s⟩=>if hx.1=0 then eps^(D-j.val)*V j s r else 0

/-- Literal own-side ordinary and completed difference tests on an
arbitrary single quotient P; no separately chosen projection per mark. -/
def paperRawQuotientTests1405 {R:Type*} [Fintype R] {D m k l:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix R (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×R) ℂ) :
    Matrix (PaperTestRows1405 D m) (Fin k×Fin l) ℂ :=
  fun row rx=>match row.1 with
  | .inl h=>(∑ z,P rx.1 (h,z)*Y z row.2)*ζ row.2 rx.2
  | .inr j=>(∑ z,P rx.1 (0,z)*markedMoment1405 t Y w u j row.2 z)*ζ row.2 rx.2

/-- The normalized matrix polynomial in exactly the same scalar ε.
Normalization removes only the common power ε^(D−j) of a marked row,
not its t_i factor. Later blocks are absent by the certified moment shape. -/
def paperNormalizedTests1405 {e D m k l:ℕ} {W:Fin D→ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ)
    (C₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ) :
    Matrix (PaperTestRows1405 D m) (Fin k×Fin l) (MvPolynomial Unit ℂ) :=
  fun row rx=> (match row.1 with
  | .inl h=>C (∑s:Fin e,C₀ h s rx.1*Y (.inl s) row.2) +
      if h=0 then ∑ j:Fin D,∑ s:Fin (W j),X ()^(D-j.val)*C (V j s rx.1*Y (.inr ⟨j,s⟩) row.2) else 0
  | .inr j=>∑ h:Fin D,if h≤j then ∑ s:Fin (W h),X ()^(j.val-h.val)*
        C (V h s rx.1*markedMoment1405 t Y w u j row.2 (.inr ⟨h,s⟩)) else 0) * C (ζ row.2 rx.2)

def paperRowScale1405 {D m:ℕ} (eps:ℂ) : PaperTestRows1405 D m→ℂ :=
  fun row=>match row.1 with
  | .inl _=>1
  | .inr j=>eps^(D-j.val)

/-- Exact coefficient readback, same original Y and weighted difference
rows. No infinitesimal or rank-continuity assumption enters the identity. -/
theorem paper_eps_readback1405 {e D m k l:ℕ} {W:Fin D→ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (PaperRows1405 e D W) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ)
    (C₀:Fin 2→Fin e→Fin k→ℂ) (V:∀j:Fin D,Fin (W j)→Fin k→ℂ)
    (hInit:∀j i (s:Fin e),markedMoment1405 t Y w u j i (.inl s)=0)
    (hLater:∀j i h (s:Fin (W h)),j<h→markedMoment1405 t Y w u j i (.inr ⟨h,s⟩)=0)
    (eps:ℂ) (row:PaperTestRows1405 D m) (rx:Fin k×Fin l) :
    paperRawQuotientTests1405 t ζ Y w u (paperPhysicalP1405 C₀ V eps) row rx =
      paperRowScale1405 eps row * ((paperNormalizedTests1405 t ζ Y w u C₀ V).map (eval (fun _=>eps))) row rx := by
  classical
  rcases row with ⟨h|j,i⟩
  · simp only [paperRawQuotientTests1405,paperPhysicalP1405,paperRowScale1405,
      paperNormalizedTests1405,Matrix.map_apply,one_mul,map_mul,map_add,eval_C]
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    congr 1
    by_cases hh:h=0
    · rw [if_pos hh]
      simp_rw [if_pos hh]
      simp only [map_sum,map_mul,map_pow,eval_X,eval_C]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro s _
      ring
    · simp [hh]
  · simp only [paperRawQuotientTests1405,paperPhysicalP1405,paperRowScale1405,
      paperNormalizedTests1405,Matrix.map_apply,map_mul,eval_C]
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    simp_rw [hInit j i,mul_zero,Finset.sum_const_zero,zero_add]
    rw [←mul_assoc]
    congr 1
    simp only [map_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh:h≤j
    · rw [if_pos hh,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [map_mul,map_pow,eval_X,eval_C,if_true]
      have he : D-j.val+(j.val-h.val)=D-h.val := by
        have hj:=j.isLt;have hhv:h.val≤j.val:=hh;omega
      have hpow:eps^(D-j.val)*eps^(j.val-h.val)=eps^(D-h.val) := by rw [←pow_add,he]
      rw [←mul_assoc,hpow]
      ring
    · have hh':j<h:=lt_of_not_ge hh
      rw [if_neg hh,map_zero,mul_zero]
      apply Finset.sum_eq_zero
      intro s _
      rw [hLater j i h s hh',mul_zero]

#print axioms paper_eps_readback1405
end
end RectangularH3.Four.V24
