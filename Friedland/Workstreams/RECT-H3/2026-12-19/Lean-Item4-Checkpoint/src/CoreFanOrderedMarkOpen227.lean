import CoreFanMarkedFactors226
import SmallWideCoreOrderedMatrix151

/-! Open rank of a concrete mark chart. Cross charts take two point lists
and use zero first-factor rows. Diagonal charts use one list and retain
the actual first-factor derivatives. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {p k n m R T G : ℕ}

private theorem ordered_mark_open227 {σ : Type*}
    (x : Fin R → Fin p → MvPolynomial σ ℂ)
    (y : Fin R → Fin n → MvPolynomial σ ℂ)
    (F : Fin p → Fin m → Fin G → MvPolynomial σ ℂ)
    (extra : Fin R → Fin p → Fin G → MvPolynomial σ ℂ)
    (z₀ : σ → ℂ)
    (hs : Function.Injective (coreOrderedMatrix151 (k := k)
      (fun l i => eval z₀ (x l i)) (fun l u => eval z₀ (y l u))
      (fun i j d => eval z₀ (F i j d)) (fun l i d => eval z₀ (extra l i d))).mulVec) :
    Contact.Generic (fun z => Function.Injective (coreOrderedMatrix151 (k := k)
      (fun l i => eval z (x l i)) (fun l u => eval z (y l u))
      (fun i j d => eval z (F i j d)) (fun l i d => eval z (extra l i d))).mulVec) := by
  let A := coreOrderedMatrix151 (k := k) x y F extra
  have ev (z : σ → ℂ) := coreOrderedMatrix_map151 (k := k) (eval z) x y F extra
  exact (Contact.generic_injective A ⟨z₀,by simpa only [A,ev] using hs⟩).mono
    (fun z hz => by simpa only [A,ev] using hz)

def coreMarkF227 (e : (Fin p × Fin n) ≃ Fin R ⊕ Fin G)
    (z : CoreMarkIndex226 R p n → ℂ) (i : Fin p) (j : Fin n) (d : Fin G) :=
  eval z (coreMarkFrame226 e (i,j) d)

def coreEvalX227 (z : CoreMarkIndex226 R p n → ℂ) (l : Fin R) (i : Fin p) :=
  z (.inl (l,i))

def coreEvalY227 (z : CoreMarkIndex226 R p n → ℂ) (l : Fin R) (j : Fin n) :=
  z (.inr (l,j))

theorem core_mark_diag_open227 (e : (Fin p × Fin n) ≃ Fin R ⊕ Fin G)
    (z₀ : CoreMarkIndex226 R p n → ℂ)
    (h₀ : Function.Injective (coreOrderedMatrix151 (k := k)
      (coreEvalX227 z₀) (coreEvalY227 z₀) (coreMarkF227 e z₀)
      (fun l i d => ∑ j, coreEvalY227 z₀ l j * coreMarkF227 e z₀ i j d)).mulVec) :
    Contact.Generic (fun z => Function.Injective (coreOrderedMatrix151 (k := k)
      (coreEvalX227 z) (coreEvalY227 z) (coreMarkF227 e z)
      (fun l i d => ∑ j, coreEvalY227 z l j * coreMarkF227 e z i j d)).mulVec) := by
  have h := ordered_mark_open227 (k := k) (coreMarkX226 (n := n)) coreMarkY226
    (fun i j d => coreMarkFrame226 e (i,j) d)
    (fun l i d => ∑ j, coreMarkY226 l j * coreMarkFrame226 e (i,j) d) z₀
  simp only [coreMarkX226,coreMarkY226,coreEvalY227,coreMarkF227,
    map_sum,map_mul,eval_X] at h ⊢
  exact h h₀

theorem core_mark_cross_open227 (e : (Fin p × Fin m) ≃ Fin T ⊕ Fin G)
    (z₀ : CoreMarkIndex226 R p n ⊕ CoreMarkIndex226 T p m → ℂ)
    (h₀ : Function.Injective (coreOrderedMatrix151 (k := k)
      (coreEvalX227 (z₀ ∘ Sum.inl)) (coreEvalY227 (z₀ ∘ Sum.inl))
      (coreMarkF227 e (z₀ ∘ Sum.inr)) 0).mulVec) :
    Contact.Generic (fun z : CoreMarkIndex226 R p n ⊕ CoreMarkIndex226 T p m → ℂ =>
      Function.Injective (coreOrderedMatrix151 (k := k)
        (coreEvalX227 (z ∘ Sum.inl)) (coreEvalY227 (z ∘ Sum.inl))
        (coreMarkF227 e (z ∘ Sum.inr)) 0).mulVec) := by
  have h := ordered_mark_open227 (k := k)
    (fun l i => rename Sum.inl (coreMarkX226 (n := n) l i))
    (fun l j => rename Sum.inl (coreMarkY226 (p := p) l j))
    (fun i j d => rename Sum.inr (coreMarkFrame226 e (i,j) d)) 0 z₀
  simp only [coreMarkX226,coreMarkY226,
    eval_rename,eval_X,Pi.zero_apply,map_zero,Pi.zero_def] at h ⊢
  exact h h₀

#print axioms core_mark_diag_open227
#print axioms core_mark_cross_open227
end
end RectangularH3.FortyEight.SmallWide
