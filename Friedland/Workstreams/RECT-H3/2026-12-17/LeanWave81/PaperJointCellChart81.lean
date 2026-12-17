import PaperPivotIncidence81
import PaperCommonDenom81

/-! A single rational chart for all cells, with the two arms of a shared
cell using a single system of equations for the same vector of values. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped BigOperators Matrix
universe u
variable {K I C : Type u} [Field K] [Fintype C] [DecidableEq C]
variable {P F : C → Type u} [∀ c, Fintype (P c)] [∀ c, DecidableEq (P c)]
  [∀ c, Fintype (F c)]

noncomputable def jointDen81 (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K)) :
    MvPolynomial I K := ∏ c, (A c).det

noncomputable def jointCoordinates81 (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (B : ∀ c, Matrix (P c) (F c) (MvPolynomial I K))
    (v : ∀ c, F c → MvPolynomial I K) : (Σ c, P c ⊕ F c) → Principal80 (jointDen81 A) :=
  fun ⟨c,j⟩ => j.elim
    (fun i => fracOnProduct81 (jointDen81 A) (∏ k ∈ Finset.univ.erase c, (A k).det)
      (-((A c).adjugate *ᵥ (B c *ᵥ v c)) i))
    (fun l => algebraMap _ _ (v c l))

theorem jointChart_covers81 (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (B : ∀ c, Matrix (P c) (F c) (MvPolynomial I K))
    (v : ∀ c, F c → MvPolynomial I K) (x : I → K)
    (h : aeval x (jointDen81 A) ≠ 0) (u : ∀ c, P c → K)
    (hu : ∀ c, (A c).map (aeval x) *ᵥ u c + (B c).map (aeval x) *ᵥ (aeval x ∘ v c) = 0) :
    specialize80 _ x h ∘ jointCoordinates81 A B v =
      fun (j : Σ c, P c ⊕ F c) => j.2.elim (u j.1) (aeval x ∘ v j.1) := by
  funext j
  rcases j with ⟨c,i | l⟩
  · have hq : jointDen81 A = (A c).det * ∏ k ∈ Finset.univ.erase c, (A k).det := by
      rw [jointDen81,mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    have hdet : aeval x (A c).det ≠ 0 := by
      intro hz
      apply h
      rw [hq, map_mul, hz, zero_mul]
    have hc := congrFun (incidence_image81 (A c) (B c) (v c) x hdet (u c) (hu c)) (.inl i)
    change specialize80 _ x h
      (fracOnProduct81 _ _ (-((A c).adjugate *ᵥ (B c *ᵥ v c)) i)) = u c i
    rw [fracOnProduct_eval81 _ _ _ _ hq x h]
    change specialize80 _ x hdet (localPivot81 (A c) (B c) (v c) i) = u c i at hc
    rw [localPivot81, map_mul, specialize_inverse81, specialize_poly81] at hc
    exact hc
  · exact specialize_poly81 _ (v c l) x h

theorem jointChart_thin81 [Fintype I]
    (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (B : ∀ c, Matrix (P c) (F c) (MvPolynomial I K))
    (v : ∀ c, F c → MvPolynomial I K)
    (hn : jointDen81 A ≠ 0)
    (hdim : Fintype.card I < ∑ c, (Fintype.card (P c) + Fintype.card (F c))) :
    ∃ p : MvPolynomial (Σ c, P c ⊕ F c) K, p ≠ 0 ∧
      ∀ (x : I → K) (_h : aeval x (jointDen81 A) ≠ 0) (u : ∀ c, P c → K),
        (∀ c, (A c).map (aeval x) *ᵥ u c + (B c).map (aeval x) *ᵥ (aeval x ∘ v c) = 0) →
        aeval (fun (j : Σ c, P c ⊕ F c) => j.2.elim (u j.1) (aeval x ∘ v j.1)) p = 0 := by
  have hh : Fintype.card I < Fintype.card (Σ c, P c ⊕ F c) := by
    simpa only [Fintype.card_sigma, Fintype.card_sum] using hdim
  obtain ⟨p,hp,hz⟩ := thin_principal80 _ hn (jointCoordinates81 A B v) hh
  refine ⟨p,hp,fun x hx u hu => ?_⟩
  rw [← jointChart_covers81 A B v x hx u hu]
  exact hz x hx

#print axioms jointChart_thin81
#print axioms jointChart_covers81
end RectangularH3.Paper
