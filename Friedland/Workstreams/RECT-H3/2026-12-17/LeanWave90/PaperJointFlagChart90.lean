import PaperJointCellChart81
import PaperFlagOutput89

/-! All physical cell records and the normalized output coordinates of the
retained support plane use a single localization. Output pivots contribute
denominator factors, not independent variables. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped BigOperators Matrix
variable {K I C : Type} [Field K] [Fintype C] [DecidableEq C]
variable {P F : C → Type} [∀ c, Fintype (P c)] [∀ c, DecidableEq (P c)]
  [∀ c, Fintype (F c)]
variable {J L O : Type} [Fintype L] [DecidableEq L]

noncomputable abbrev jointFlagDen90 (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) : MvPolynomial I K :=
  (M.submatrix e id).det * jointDen81 A

noncomputable def jointFlagCoordinates90
    (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (B : ∀ c, Matrix (P c) (F c) (MvPolynomial I K))
    (v : ∀ c, F c → MvPolynomial I K)
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) (pick : O → J × L) :
    ((Σ c, P c ⊕ F c) ⊕ O) → Principal80 (jointFlagDen90 A M e) :=
  Sum.elim (fun ⟨c,j⟩ => j.elim
    (fun i => fracOnProduct81 (jointFlagDen90 A M e)
      ((M.submatrix e id).det * ∏ k ∈ Finset.univ.erase c, (A k).det)
      (-((A c).adjugate *ᵥ (B c *ᵥ v c)) i))
    (fun l => algebraMap _ _ (v c l)))
    (fun j => flagOutput89 M e (jointDen81 A) (pick j).1 (pick j).2)

theorem joint_flag_chart_covers90
    (A : ∀ c, Matrix (P c) (P c) (MvPolynomial I K))
    (B : ∀ c, Matrix (P c) (F c) (MvPolynomial I K))
    (v : ∀ c, F c → MvPolynomial I K)
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) (pick : O → J × L)
    (x : I → K) (h : aeval x (jointFlagDen90 A M e) ≠ 0) (u : ∀ c, P c → K)
    (hu : ∀ c, (A c).map (aeval x) *ᵥ u c +
      (B c).map (aeval x) *ᵥ (aeval x ∘ v c) = 0) :
    specialize80 _ x h ∘ jointFlagCoordinates90 A B v M e pick =
      Sum.elim (fun (j : Σ c, P c ⊕ F c) => j.2.elim (u j.1) (aeval x ∘ v j.1))
        (fun j => ((M.map (aeval x))*(((M.map (aeval x)).submatrix e id)⁻¹)) (pick j).1 (pick j).2) := by
  funext j
  rcases j with ⟨c,i|l⟩ | j
  · have he : jointDen81 A = (A c).det * ∏ k ∈ Finset.univ.erase c, (A k).det := by
      rw [jointDen81,mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ c)]
    have hq : jointFlagDen90 A M e = (A c).det *
        ((M.submatrix e id).det * ∏ k ∈ Finset.univ.erase c, (A k).det) := by
      rw [jointFlagDen90,he]
      ac_rfl
    have hd : aeval x (A c).det ≠ 0 := by
      intro hz
      apply h
      rw [hq,map_mul,hz,zero_mul]
    have hc := congrFun (incidence_image81 (A c) (B c) (v c) x hd (u c) (hu c)) (.inl i)
    change specialize80 _ x h
      (fracOnProduct81 (jointFlagDen90 A M e)
        ((M.submatrix e id).det * ∏ k ∈ Finset.univ.erase c, (A k).det)
        (-((A c).adjugate *ᵥ (B c *ᵥ v c)) i)) = u c i
    rw [fracOnProduct_eval81 _ _ _ _ hq x h]
    change specialize80 _ x hd (localPivot81 (A c) (B c) (v c) i) = u c i at hc
    rw [localPivot81,map_mul,specialize_inverse81,specialize_poly81] at hc
    exact hc
  · exact specialize_poly81 _ (v c l) x h
  · exact flag_output_specializes89 M e (jointDen81 A) x h (pick j).1 (pick j).2

#print axioms joint_flag_chart_covers90
end RectangularH3.Paper
