import ProjectiveOpen

/-! PROJECTIVE_RECORD §1. A prescribed coordinate anchor set, arbitrarily
many general owners subject to the sharp projective inequality, a surjective
output frame, and no zero projected marks all hold on one principal open. -/
namespace RectangularH3.Projective
open Matrix MvPolynomial
noncomputable section
variable {K A T U D J I σ : Type*} [Field K]

/-- The projection can be made onto on a common nonempty open of the
unreduced parameter space. -/
theorem onto_open [Fintype J] [Fintype D]
    (F : Matrix D J (MvPolynomial σ K))
    (hd : Fintype.card D ≤ Fintype.card J)
    (hf : ∀ G : Matrix D J K, ∃ w, F.map (eval w) = G) :
    Contact.Generic (fun w : σ → K => Function.Surjective (F.map (eval w)).mulVec) := by
  classical
  apply Contact.generic_surjective
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  let G : Matrix D J K := of fun d j => if e d = j then 1 else 0
  obtain ⟨w,hw⟩ := hf G
  refine ⟨w,?_⟩
  rw [hw]
  intro y
  refine ⟨Function.extend e y 0,?_⟩
  funext d
  simp [G,mulVec_apply_eq_sum,e.injective.extend_apply]

/-- One nonzero coordinate on a test point suffices. -/
theorem projected_nonzero_open [Fintype J]
    (F : Matrix D J (MvPolynomial σ K)) (x : J → MvPolynomial σ K)
    (h : ∃ w : σ → K, ∃ d : D, ((F.map (eval w)) *ᵥ (fun j => eval w (x j))) d ≠ 0) :
    Contact.Generic (fun w : σ → K =>
      (F.map (eval w)) *ᵥ (fun j => eval w (x j)) ≠ 0) := by
  obtain ⟨w,d,hw⟩ := h
  have hs (v : σ → K) : eval v ((F *ᵥ x) d) =
      ((F.map (eval v)) *ᵥ (fun j => eval v (x j))) d := by
    simp only [mulVec_apply_eq_sum,map_sum,map_mul,Matrix.map_apply]
  refine ⟨(F *ᵥ x) d,?_ ,?_⟩
  · intro hz
    rw [← hs,hz,map_zero] at hw
    exact hw rfl
  · intro v hv hz
    rw [hs,hz] at hv
    exact hv rfl

variable [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T]
  [Fintype U] [Fintype D]

/-- A valid affine family requires that each matrix and owner list can be
prescribed *together*. This property need not hold simultaneously for the
different tests subsequently intersected. -/
def FreePair (F : Matrix D (A ⊕ T) (MvPolynomial σ K))
    (x : U → A ⊕ T → MvPolynomial σ K) : Prop :=
  ∀ G : Matrix D (A ⊕ T) K, ∀ y : U → A ⊕ T → K, ∃ w : σ → K,
    F.map (eval w) = G ∧ (fun u j => eval w (x u j)) = y

omit [Fintype A] [Fintype T] [Fintype U] in
theorem eval_frame (x : U → A ⊕ T → MvPolynomial σ K) (w : σ → K) :
    (fun i j => eval w (Sum.elim (fun a : A => Pi.single (.inl a) 1) x i j)) =
      anchored (fun i j => eval w (x i j)) := by
  funext i j
  cases i <;> simp [anchored,Pi.single_apply,apply_ite (eval w)]

/-- Actual projective conditions, not just an abstract rank bound. -/
def Frame (F : Matrix D (A ⊕ T) K) (x : U → A ⊕ T → K) : Prop :=
  Function.Surjective F.mulVec ∧ (∀ i, F *ᵥ anchored x i ≠ 0) ∧
    Interpolates F (anchored x)

theorem frame_generic (F : Matrix D (A ⊕ T) (MvPolynomial σ K))
    (x : U → A ⊕ T → MvPolynomial σ K) (free : FreePair F x)
    (hd : 1 ≤ Fintype.card D) (hsize : Fintype.card D ≤ Fintype.card A+Fintype.card T)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    Contact.Generic (fun w : σ → K => Frame (F.map (eval w)) (fun i j => eval w (x i j))) := by
  classical
  let Xs : A ⊕ U → A ⊕ T → MvPolynomial σ K :=
    Sum.elim (fun a : A => Pi.single (.inl a) 1) x
  have gon := onto_open F (by simpa only [Fintype.card_sum] using hsize)
    (fun G => by obtain ⟨w,hw,_⟩ := free G 0; exact ⟨w,hw⟩)
  have gi : Contact.Generic (fun w : σ → K => Interpolates
      (F.map (eval w)) (fun i j => eval w (Xs i j))) := by
    apply generic_interpolation
    obtain ⟨G,y,hGy⟩ := anchored_witness K A T U D hd hc
    obtain ⟨w,hw,hy⟩ := free G y
    refine ⟨w,?_⟩
    dsimp only [Xs]
    rw [eval_frame,hw,hy]
    exact hGy
  have gn : Contact.Generic (fun w : σ → K => ∀ i,
      (F.map (eval w)) *ᵥ (fun j => eval w (Xs i j)) ≠ 0) := by
    apply Contact.generic_forall
    intro i
    apply projected_nonzero_open F (Xs i)
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hd
    obtain ⟨z⟩ : Nonempty (A ⊕ T) := Fintype.card_pos_iff.mp
      (by rw [Fintype.card_sum]; exact hd.trans hsize)
    let G : Matrix D (A ⊕ T) K := of fun _ _ => 1
    let y : U → A ⊕ T → K := fun _ => Pi.single z 1
    obtain ⟨w,hw,hy⟩ := free G y
    refine ⟨w,d,?_⟩
    have he : (fun j => eval w (Xs i j)) = anchored y i := by
      exact congrFun ((eval_frame x w).trans (congrArg anchored hy)) i
    rw [hw,he]
    cases i <;> simp [G,y,anchored]
  apply (gon.and (gn.and gi)).mono
  rintro w ⟨h1,h2,h3⟩
  have he : (fun i j => eval w (Xs i j)) = anchored (fun i j => eval w (x i j)) :=
    eval_frame x w
  rw [he] at h3
  exact ⟨h1,fun i => by rw [← he]; exact h2 i,h3⟩

#print axioms frame_generic
end
end RectangularH3.Projective
