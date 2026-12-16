import MovingJets28

/-! Every independent selected contact direction at a label is a genuine
    additional saving in the cost of its tangent image. The two radial
    dimensions are accounted for separately (scaling kernel, radial line).
-/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {a b r p : ℕ}

theorem fiber_cost28 (S Q T : Submodule ℂ V) (x : V) (hx : x ≠ 0)
    (hS : x ∈ S) (hQ : x ∈ Q) (hT : x ∈ T)
    {J : Type*} [Fintype J] (Y : J → V) (hy : ∀ j, Y j ∈ T ⊓ S)
    (hi : LinearIndependent ℂ (fun j => Q.mkQ (Y j))) :
    finrank ℂ (T.map S.mkQ) + Fintype.card J + 1 ≤ finrank ℂ T := by
  let W := T ⊓ S
  have h₁ := (S.mkQ.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ← T.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h₁
  have h₂ := (Q.mkQ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
    ← W.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h₂
  have he : 0 < finrank ℂ (W ⊓ Q : Submodule ℂ V) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨x,⟨⟨hT,hS⟩,hQ⟩⟩,fun h => hx (congrArg Subtype.val h)⟩
  have hu : Submodule.span ℂ (Set.range (fun j => Q.mkQ (Y j))) ≤ W.map Q.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Y j,hy j,rfl⟩
  have hr := Submodule.finrank_mono hu
  rw [finrank_span_eq_card hi] at hr
  change finrank ℂ (T.map S.mkQ) + finrank ℂ W = finrank ℂ T at h₁
  omega

theorem pair_size28 (z : Marks25 r a b → ℂ) (t : Fin r) (hz : Radial25 z t ≠ 0) :
    finrank ℂ (LinearMap.range (pairMap28 z t)) + 1 ≤ a+b := by
  let x := fun k => z (t,Sum.inl k)
  let y := fun j => z (t,Sum.inr j)
  have h : (x,-y) ∈ LinearMap.ker (pairMap28 z t) := by
    apply LinearMap.mem_ker.mpr
    funext j k
    simp [pairMap28,x,y]
  have hne : (x,-y) ≠ (0 : (Fin a → ℂ) × (Fin b → ℂ)) := by
    intro e
    have he : x = 0 := congrArg Prod.fst e
    apply hz
    funext j k
    change y j * x k = 0
    rw [he]
    exact mul_zero _
  have hk : 0 < finrank ℂ (LinearMap.ker (pairMap28 z t)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_,h⟩,fun h' => hne (congrArg Subtype.val h')⟩
  have hd := (pairMap28 z t).finrank_range_add_finrank_ker
  rw [Module.finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at hd
  omega

theorem selected_cost28 (z : Marks25 r a b → ℂ)
    (S Q : Submodule ℂ (Fin b → Fin a → ℂ))
    (t : Fin p → Fin r) (Y : Fin p → Fin b → Fin a → ℂ)
    (hi : LinearIndependent ℂ (fun l => Q.mkQ (Y l)))
    (hY : ∀ l, Y l ∈ LinearMap.range (pairMap28 z (t l)) ⊓ S)
    (i : Fin r) (hs : Radial25 z i ∈ S) (hq : Radial25 z i ∈ Q) (hr : Radial25 z i ≠ 0) :
    finrank ℂ ((LinearMap.range (pairMap28 z i)).map S.mkQ) +
      Fintype.card {l // t l = i} + 2 ≤ a+b := by
  have ht : Radial25 z i ∈ LinearMap.range (pairMap28 z i) := by
    refine ⟨(fun k => z (i,Sum.inl k),0),?_⟩
    funext j k
    simp [pairMap28,Radial25]
  have hf (l : {l // t l = i}) : Y l.val ∈ LinearMap.range (pairMap28 z i) ⊓ S := by
    simpa only [l.property] using hY l.val
  have h := fiber_cost28 S Q _ _ hr hs hq ht (fun l : {l // t l = i} => Y l.val) hf
    (hi.comp Subtype.val Subtype.val_injective)
  have h' := pair_size28 z i hr
  omega

#print axioms fiber_cost28
#print axioms pair_size28
#print axioms selected_cost28
end
end RectangularH3.FortyEight
