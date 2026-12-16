import SplitAvoidHyperplane
import SplitSquarePool

namespace RectangularH3.Contact
open Module
variable {K V U W : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

/-- Two private outputs and a genuine common output. The first owner
is rotated by the flag-preserving shear, and the second supplies a
nonzero residual from its actual private kernel. No free exterior owner. -/
theorem pool_two_actual_residuals (P L : U →ₗ[K] V) (Q M : W →ₗ[K] V)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (d : V) (α : V →ₗ[K] K) (ha : α d = 0)
    (hR : finrank K ((LinearMap.ker P).map L) + 1 = finrank K V)
    (hd : d ∉ (LinearMap.ker P).map L)
    (z : W) (hz : Q z = 0) (hn : M z ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e d = d ∧ (∀ x, α (e x) = α x) ∧
      Function.Surjective (fun x : U × W =>
        (e (P x.1), Q x.2, e (L x.1) + M x.2)) := by
  let R := (LinearMap.ker P).map L
  let v := M z
  obtain ⟨e,hed,hea,hev⟩ := square_rotate_away_residual R d v α ha hR hd hn
  refine ⟨e,hed,hea,?_⟩
  rintro ⟨a,b,c⟩
  obtain ⟨u,hu⟩ := hP (e.symm a)
  obtain ⟨w,hw⟩ := hQ b
  let R' := R.map e.toLinearMap
  have hr' : finrank K R' + 1 = finrank K V := by
    rw [← (e.submoduleMap R).finrank_eq]
    exact hR
  have htop : R' ⊔ K ∙ v = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hev]
    exact hr'
  have hrem : c - (e (L u) + M w) ∈ R' ⊔ K ∙ v := by rw [htop]; trivial
  obtain ⟨a',ha',b',hb',he⟩ := Submodule.mem_sup.mp hrem
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hb'
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ R, e x = a' := ha'
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ LinearMap.ker P, L y = x := hx
  refine ⟨(u+y,w+q•z),?_⟩
  have hy' := LinearMap.mem_ker.mp hy
  have hu' : e (P u) = a := by rw [hu,LinearEquiv.apply_symm_apply]
  have hlast : e (L u) + e (L y) + (M w + q • M z) = c := by
    change q • M z = b' at hq
    rw [hq]
    calc
      _ = (e (L u) + M w) + (e (L y) + b') := by abel
      _ = _ := by rw [he]; abel
  simp [map_add,map_smul,hu',hy',hw,hz,hlast]

#print axioms pool_two_actual_residuals
end RectangularH3.Contact
