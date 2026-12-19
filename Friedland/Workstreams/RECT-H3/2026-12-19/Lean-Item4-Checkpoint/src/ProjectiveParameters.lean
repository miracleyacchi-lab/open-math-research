import ProjectiveFrame

/-! Canonical shared parameters and joint interpolation in PROJECTIVE_RECORD.
Every coordinate of the output frame and every owner is an actual variable. -/
namespace RectangularH3.Projective
open MvPolynomial Matrix
noncomputable section

abbrev Parameters (A T U D : Type*) := (D ⊕ U) × (A ⊕ T)

variable {K A T U D σ : Type*} [Field K] [DecidableEq A] [DecidableEq T]
  [Fintype A] [Fintype T] [Fintype U] [Fintype D]

def projection (w : Parameters A T U D → K) : Matrix D (A ⊕ T) K :=
  of fun d j => w (.inl d,j)

def owners (w : Parameters A T U D → K) : U → A ⊕ T → K :=
  fun u j => w (.inr u,j)

/-- Simultaneous rank and interpolation at one unrestricted array of raw input
coordinates. For u≤a' the second conjunct gives full owner row rank. -/
theorem generic_with_owner_rank (F : Matrix D (A ⊕ T) (MvPolynomial σ K))
    (x : U → A ⊕ T → MvPolynomial σ K) (free : FreePair F x)
    (hd : 1 ≤ Fintype.card D) (hsize : Fintype.card D ≤ Fintype.card A+Fintype.card T)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    Contact.Generic (fun w : σ → K =>
      Frame (F.map (eval w)) (fun i j => eval w (x i j)) ∧
      (Fintype.card U ≤ Fintype.card A+Fintype.card T →
        Function.Surjective ((of x).map (eval w)).mulVec)) := by
  have hf := frame_generic F x free hd hsize hc
  by_cases hu : Fintype.card U ≤ Fintype.card A+Fintype.card T
  · have hx : ∀ G : Matrix U (A ⊕ T) K, ∃ w, (of x).map (eval w) = G := by
      intro G
      obtain ⟨w,_,hw⟩ := free 0 G
      exact ⟨w,Matrix.ext fun u j => congrFun (congrFun hw u) j⟩
    have ho := onto_open (of x) (by simpa only [Fintype.card_sum] using hu) hx
    exact (hf.and ho).mono (fun _ h => ⟨h.1,fun _ => h.2⟩)
  exact hf.mono (fun _ h => ⟨h,fun h' => (hu h').elim⟩)

/-- PROJECTIVE_RECORD §1, including the prescribed first k coordinate
vectors and nonzero images.  This is not conditional on genericity,
a rank certificate, or the existence of a full quotient record. -/
theorem projective_interpolation (K A T U D : Type*) [Field K]
    [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T] [Fintype U] [Fintype D]
    (hd : 1 ≤ Fintype.card D) (hsize : Fintype.card D ≤ Fintype.card A+Fintype.card T)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    Contact.Generic (fun w : Parameters A T U D → K =>
      Frame (projection w) (owners w) ∧
      (Fintype.card U ≤ Fintype.card A+Fintype.card T →
        Function.Surjective (of (owners w)).mulVec)) := by
  let F : Matrix D (A ⊕ T) (MvPolynomial (Parameters A T U D) K) :=
    of fun d j => X (.inl d,j)
  let x : U → A ⊕ T → MvPolynomial (Parameters A T U D) K := fun u j => X (.inr u,j)
  have hf : FreePair F x := by
    intro G y
    refine ⟨fun p => Sum.elim G y p.1 p.2,?_,?_⟩
    · ext d j
      simp [F]
      rfl
    · funext u j
      simp [x]
      rfl
  apply (generic_with_owner_rank F x hf hd hsize hc).mono
  intro w hw
  have hF : F.map (eval w) = projection w := by
    ext d j
    simp [F,projection]
  have hx : (fun i j => eval w (x i j)) = owners w := by
    funext i j
    simp [x,owners]
  have hm : (of x).map (eval w) = of (owners w) := by
    ext i j
    simp [x,owners]
  rwa [hF,hx,hm] at hw

#print axioms projective_interpolation
end
end RectangularH3.Projective
