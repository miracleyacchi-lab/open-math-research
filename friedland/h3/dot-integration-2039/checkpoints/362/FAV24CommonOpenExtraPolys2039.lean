import FAV24ReceiverBlocks2039

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {G I J V E : Type*} [Fintype G] [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq G]

/-- The actual receiver common-open argument can also keep finitely
many honest nonzero polynomial minors nonzero. This is the common-Y,Z
intersection needed by special retained baseline adjugate columns; it
never substitutes an arbitrary quotient matrix for an actual receiver. -/
theorem receiver_common_open_extra2039
    (T : Matrix (G×I) J (MvPolynomial V ℂ)) (tag : J→G)
    (support : ∀g i j,tag j≠g→T (g,i) j=0)
    (fills : ∀g,∃w : V→ℂ,
      Function.Surjective (receiverBlock2039 (T.map (eval w)) tag g).mulVec)
    (p : E→MvPolynomial V ℂ) (nonzero : ∀e,p e≠0) :
    ∃w : V→ℂ,Function.Surjective (T.map (eval w)).mulVec ∧ ∀e,eval w (p e)≠0 := by
  classical
  have gen (g : G) : Contact.Generic (fun w:V→ℂ =>
      Function.Surjective (receiverBlock2039 (T.map (eval w)) tag g).mulVec) := by
    obtain ⟨w,h⟩ := fills g
    have gen' := Contact.generic_surjective (receiverBlock2039 T tag g)
      ⟨w,by rw [receiverBlockMap2039]; exact h⟩
    exact gen'.mono (fun w h=>by rwa [receiverBlockMap2039] at h)
  have extra (e : E) : Contact.Generic (fun w:V→ℂ=>eval w (p e)≠0) :=
    ⟨p e,nonzero e,fun _ h=>h⟩
  obtain ⟨w,hw,hp⟩ := ((Contact.generic_forall gen).and (Contact.generic_forall extra)).nonempty
  refine ⟨w,surj_of_receiver_blocks2039 _ tag ?_ hw,hp⟩
  intro g i j hn
  simp [support g i j hn]

#print axioms receiver_common_open_extra2039
end
end RectangularH3.FA2039S
