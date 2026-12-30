import FAV24PacketLeading2039

open RectangularH3 Matrix MvPolynomial
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

variable {R : Type*} [CommRing R]
variable {G I J : Type*} [Fintype J] [DecidableEq G]

/-- All columns assigned to this actual receiver and no unrelated
columns of the same row projection. -/
def receiverBlock2039 (T : Matrix (G×I) J R) (tag : J→G) (g : G) :
    Matrix I J R := fun i j=>if tag j=g then T (g,i) j else 0

omit [Fintype J] in
theorem receiverBlockMap2039 {S : Type*} [CommRing S]
    (f : R→+* S) (T : Matrix (G×I) J R) (tag : J→G) (g : G) :
    (receiverBlock2039 T tag g).map f=receiverBlock2039 (T.map f) tag g := by
  ext i j
  by_cases h : tag j=g <;> simp [receiverBlock2039,h]

/-- The common assembled physical tangent witness follows from actual
receiver ranks only because every retained column has exactly its designated
receiver support. Mere marginal projection ranks do not suffice. -/
theorem surj_of_receiver_blocks2039 (T : Matrix (G×I) J R) (tag : J→G)
    (support : ∀g i j,tag j≠g→T (g,i) j=0)
    (fills : ∀g,Function.Surjective (receiverBlock2039 T tag g).mulVec) :
    Function.Surjective T.mulVec := by
  classical
  intro f
  choose w eq using fun g=>fills g (fun i=>f (g,i))
  refine ⟨fun j=>w (tag j) j,?_⟩
  ext x
  rcases x with ⟨g,i⟩
  have hi := congrFun (eq g) i
  change ∑ j,T (g,i) j*w (tag j) j = _
  rw [←hi]
  change ∑ j,T (g,i) j*w (tag j) j =
    ∑ j,receiverBlock2039 T tag g i j*w g j
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : tag j=g
  · simp [receiverBlock2039,h]
  · simp [receiverBlock2039,h,support g i j h]

/-- One actual polynomial column matrix is shared by all the receivers.
The open conditions are multiplied before numerical specialization. -/
theorem receiver_common_open2039 {V : Type*}
    [Fintype G] [Fintype I]
    (T : Matrix (G×I) J (MvPolynomial V ℂ)) (tag : J→G)
    (support : ∀g i j,tag j≠g→T (g,i) j=0)
    (fills : ∀g,∃w : V→ℂ,
        Function.Surjective (receiverBlock2039 (T.map (eval w)) tag g).mulVec) :
    ∃w : V→ℂ,Function.Surjective (T.map (eval w)).mulVec := by
  classical
  have gen (g : G) : Contact.Generic (fun w:V→ℂ =>
      Function.Surjective (receiverBlock2039 (T.map (eval w)) tag g).mulVec) := by
    obtain ⟨w,h⟩ := fills g
    have gen' := Contact.generic_surjective (receiverBlock2039 T tag g)
      ⟨w,by rw [receiverBlockMap2039]; exact h⟩
    exact gen'.mono (fun w h=>by rwa [receiverBlockMap2039] at h)
  obtain ⟨w,hw⟩ := (Contact.generic_forall gen).nonempty
  refine ⟨w,surj_of_receiver_blocks2039 _ tag ?_ hw⟩
  intro g i j hn
  simp [support g i j hn]

#print axioms surj_of_receiver_blocks2039
#print axioms receiver_common_open2039
end
end RectangularH3.FA2039S
