import ContactPlane30

/-! Reconstruct one literal Jacobian relation from a tuple in all
    geometric tangent intersections. A projected relation is not
    counted as genuine until the third-factor velocities are built. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r : ℕ}

abbrev QuotPair30 (z : TripleMarks28 r a b c → ℂ) :=
  (Fin b → Fin a → ℂ) ⧸ radialSpan28 z

abbrev PlaneProduct30 (z : TripleMarks28 r a b c → ℂ) :=
  ∀ i, localPlane30 z i

def planeSum30 (z : TripleMarks28 r a b c → ℂ) :
    PlaneProduct30 z →ₗ[ℂ] (Fin c → QuotPair30 z) :=
  LinearMap.pi fun k => ∑ i, zMark29 z i k •
    ((localPlane30 z i).subtype.comp (LinearMap.proj i))

theorem plane_sum30 (z : TripleMarks28 r a b c → ℂ) (v : PlaneProduct30 z) (k : Fin c) :
    planeSum30 z v k = ∑ i, zMark29 z i k • (v i).val := by
  simp only [planeSum30,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,Submodule.subtype_apply]

theorem realize_plane30 (z : TripleMarks28 r a b c → ℂ)
    (v : PlaneProduct30 z) (hv : v ∈ LinearMap.ker (planeSum30 z)) :
    ∃ u ∈ jacKernel28 z, ∀ i, (radialSpan28 z).mkQ (component28 z i u) = (v i).val := by
  let Q := radialSpan28 z
  let X := z ∘ Sum.inl
  have h (i : Fin r) : ∃ w, Q.mkQ (pairMap28 X i w) = (v i).val := by
    obtain ⟨_,⟨⟨w,rfl⟩,_⟩,hw⟩ := (v i).property
    exact ⟨w,hw⟩
  choose w hw using h
  let U := fun i => pairMap28 X i (w i)
  have hr (k : Fin c) : (∑ i, zMark29 z i k • U i) ∈ Q := by
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (∑ i, zMark29 z i k • U i) = 0
    simp only [U,map_sum,map_smul,hw]
    exact (plane_sum30 z v k).symm.trans (congrFun (LinearMap.mem_ker.mp hv) k)
  choose f hf using fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hr k)
  let u : Vel28 r a b c → ℂ := fun (i,s) =>
    s.elim (w i).1 (Sum.elim (w i).2 (fun k => -f k i))
  refine ⟨u,?_,hw⟩
  apply LinearMap.mem_ker.mpr
  funext ⟨x,j,k⟩
  change ((jac28 r a b c).map (MvPolynomial.eval z)).mulVec u (x,j,k) = 0
  rw [jac_action28]
  have he := (sub_eq_zero.mpr (hf k).symm)
  rw [← Finset.sum_sub_distrib] at he
  have he' := congrFun (congrFun he j) x
  simp only [Finset.sum_apply] at he'
  refine Eq.trans (Finset.sum_congr rfl ?_) he'
  intro i _
  simp [u,U,X,pairMap28,zMark29,Radial25]
  ring

#print axioms plane_sum30
#print axioms realize_plane30
end
end RectangularH3.FortyEight
