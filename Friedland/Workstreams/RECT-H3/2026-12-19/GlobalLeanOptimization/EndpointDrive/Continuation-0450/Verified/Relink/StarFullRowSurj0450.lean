import StarGenericGrid0411
namespace RectangularH3.StarBlocks0338
open Matrix

theorem full_row_surj {F R C R' : Type*} [Field F] [Finite R'] [Fintype C]
    (A : Matrix R C F) (f : R'→R) (e : R' ≃ R)
    (h : Function.Surjective (A.submatrix f id).mulVec) : Function.Surjective A.mulVec := by
  classical
  have hi : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨v,hv⟩ := h (fun k => if k=i then 1 else 0)
    have he : (A.submatrix f id).mulVec v i=(A.submatrix f id).mulVec v j := by
      change A.mulVec v (f i)=A.mulVec v (f j)
      rw [hij]
    rw [hv] at he
    have hn : j ≠ i := fun hj => hne hj.symm
    simp [hn] at he
  have hs : Function.Surjective f := (Finite.injective_iff_surjective_of_equiv e).mp hi
  intro t
  obtain ⟨v,hv⟩ := h (t ∘ f)
  refine ⟨v,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := hs i
  have he := congrFun hv j
  change A.mulVec v (f j)=t (f j) at he
  exact he

#print axioms full_row_surj
end RectangularH3.StarBlocks0338
