import HigherActualPrivateQuotient1422

namespace RectangularH3.LowDeficit
open LinearMap

/-- The actual first two private rows and their own quotient give coordinates
for the same retained physical space. Their two injections and the quotient
coordinate are read back literally, as needed by the height-three row bank. -/
theorem higher_actual_private_split1422
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (L R : Y →ₗ[ℂ] W)
    (hLR : Function.Injective (fun x : Y × Y => L x.1 + R x.2)) :
    let S := LinearMap.range L ⊔ LinearMap.range R
    ∃ e : (Y × Y) × (W ⧸ S) ≃ₗ[ℂ] W,
      (∀ u : Y, e.toLinearMap ((u,0),0) = L u) ∧
      (∀ v : Y, e.toLinearMap ((0,v),0) = R v) ∧
      (∀ t : (Y × Y) × (W ⧸ S), S.mkQ (e.toLinearMap t) = t.2) := by
  dsimp only
  let S := LinearMap.range L ⊔ LinearMap.range R
  obtain ⟨s,hs⟩ := S.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  have hq (d : W ⧸ S) : S.mkQ (s d) = d := LinearMap.congr_fun hs d
  have hL (u : Y) : S.mkQ (L u) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (show LinearMap.range L ≤ S from le_sup_left) (LinearMap.mem_range_self L u)
  have hR (u : Y) : S.mkQ (R u) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (show LinearMap.range R ≤ S from le_sup_right) (LinearMap.mem_range_self R u)
  let T := (L.coprod R).coprod s
  have hT (t : (Y × Y) × (W ⧸ S)) : S.mkQ (T t) = t.2 := by
    change S.mkQ (L t.1.1 + R t.1.2 + s t.2) = t.2
    rw [map_add,map_add,hL,hR,hq,add_zero,zero_add]
  have hi : Function.Injective T := by
    rintro ⟨⟨u,v⟩,d⟩ ⟨⟨u',v'⟩,d'⟩ h
    have hd : d = d' := (hT _).symm.trans ((congrArg S.mkQ h).trans (hT _))
    subst d'
    have hp : L u + R v + s d = L u' + R v' + s d := h
    exact Prod.ext (hLR (add_right_cancel hp)) rfl
  have ho : Function.Surjective T := by
    intro w
    let z := w - s (S.mkQ w)
    have hz : z ∈ S := by
      have he : S.mkQ z = 0 := by
        change S.mkQ (w - s (S.mkQ w)) = 0
        rw [map_sub,hq,sub_self]
      exact (Submodule.Quotient.mk_eq_zero S).mp he
    obtain ⟨_,⟨u,hu⟩,_,⟨v,hv⟩,h⟩ := Submodule.mem_sup.mp hz
    refine ⟨((u,v),S.mkQ w),?_⟩
    change L u + R v + s (S.mkQ w) = w
    rw [hu,hv,h]
    exact sub_add_cancel _ _
  let e := LinearEquiv.ofBijective T ⟨hi,ho⟩
  refine ⟨e,fun u => ?_,fun u => ?_,hT⟩
  · change L u + R 0 + s 0 = L u
    simp
  · change L 0 + R u + s 0 = R u
    simp

#print axioms higher_actual_private_split1422
end RectangularH3.LowDeficit
