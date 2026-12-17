import SixOneLiteralRank138

/-! The v=0 case has two adjacent disjoint width-q bins; the shared
boundary in the nonzero-remainder layout is deliberately absent. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {ell q m K : ℕ} [NeZero ell]

theorem short_bin_eval_zero (v : Fin ell) (u : Fin ell → F) (hq : 0<q) (hu : ∀ i,u i≠0)
    (t : Fin m → F) (z : Fin m → Fin ell → F) (c : F)
    (ht : Function.Injective t) (hc : c≠0)
    (hdet : (binH (Equiv.addRight v) u (splitExp q v)).det = C c * ∏ i,(X-C (t i)))
    (hrow : ∀ i (y : Fin ell → F), (∑ j,z i j*y j)=0 ↔
      ∃ x,(evalMatrix (t i) (binH (Equiv.addRight v) u (splitExp q v))).mulVec x=y)
    (f : BinVec F ell) (hf : ∀ j,(f j).degree<q)
    (heval : ∀ i,rootRow (t i) (z i) f=0) : f=0 := by
  let H := binH (Equiv.addRight v) u (splitExp q v)
  have himage (i : Fin m) : ∃ x,(evalMatrix (t i) H).mulVec x=(fun j => (f j).eval (t i)) :=
    (hrow i _).mp ((rootRow_apply (t i) (z i) f).symm.trans (heval i))
  obtain ⟨g,hg⟩ := (bin_polynomial_image_iff H f t ht c hc hdet).mp himage
  have hg0 : g=0 := by
    apply cyclic_short_bin_zero (Equiv.addRight v) u (splitExp q v) hu f g hq
    · intro i
      by_cases h : f i=0
      · simpa [h] using hq
      · exact (natDegree_lt_iff_degree_lt h).mpr (hf i)
    · intro i
      unfold splitExp
      split <;> omega
    · intro i
      rw [← hg]
      exact binH_apply _ u _ g i
  rw [← hg,hg0,Matrix.mulVec_zero]

def disjointPlacedTests (q : ℕ) (h : q+q≤K) (t : Fin m → F) (z : Fin m → Fin ell → F) :
    Cols F K ell →ₗ[F] ((Fin m → F) × (Fin m → F)) :=
  ((LinearMap.pi fun i => (rootRow (t i) (z i)).comp (colPoly 0 q (by omega))).prod
    (LinearMap.pi fun i => (rootRow (t i) (z i)).comp (colPoly q q h)))

theorem placed_div_fits (q : ℕ) (v : Fin ell) (hv : v.val=0)
    (hbudget : 2*(ell*q+v.val)≤K*ell) : q+q≤K := by
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos ell)
  simpa [hv,two_mul,Nat.add_mul,Nat.mul_comm q ell] using hbudget

theorem paired_lit_div_surj (q : ℕ) (v : Fin ell) (hq : 0<q) (hv : v.val=0)
    (hbudget : 2*(ell*q+v.val)≤K*ell) (hR : ChosenRootRoster v q) :
    ∃ (t : Fin (ell*q+v.val) → ℂ) (z : Fin (ell*q+v.val) → Fin ell → ℂ),
      Function.Injective t ∧ (∀ i,t i≠0) ∧
      Function.Surjective (disjointPlacedTests q (placed_div_fits q v hv hbudget) t z) := by
  obtain ⟨u,t,z,c,hu,ht,ht0,hc,hdet,hrow⟩ := hR
  let m := ell*q+v.val
  let h : q+q≤K := placed_div_fits q v hv hbudget
  let D := disjointPlacedTests q h t z
  let U : LinearMap.ker D →ₗ[ℂ] Cols ℂ (K-(q+q)) ell :=
    LinearMap.pi fun i =>
      (LinearMap.proj (colOffset (q+q) (K-(q+q)) (by omega) i) :
        Cols ℂ K ell →ₗ[ℂ] (Fin ell → ℂ)).comp (LinearMap.ker D).subtype
  have hinj : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxD := LinearMap.mem_ker.mp x.property
    have hx1 : colPoly 0 q (by omega) x.val=0 := by
      refine short_bin_eval_zero v u hq hu t z c ht hc hdet hrow _ ?_ ?_
      · exact colPoly_degree _ _ _ _
      · intro i
        exact congrFun (congrArg Prod.fst hxD) i
    have hx2 : colPoly q q h x.val=0 := by
      refine short_bin_eval_zero v u hq hu t z c ht hc hdet hrow _ ?_ ?_
      · exact colPoly_degree _ _ _ _
      · intro i
        exact congrFun (congrArg Prod.snd hxD) i
    apply Subtype.ext
    funext k j
    by_cases h1 : k.val<q
    · have he := congrArg (fun f : BinVec ℂ ell => (f j).coeff k.val) hx1
      change (colPoly 0 q _ x.val j).coeff k.val=(0:Polynomial ℂ).coeff _ at he
      rw [colPoly_coeff,dif_pos h1,coeff_zero] at he
      simpa [colOffset] using he
    · by_cases h2 : k.val<q+q
      · let l := k.val-q
        have hl : l<q := by omega
        have he := congrArg (fun f : BinVec ℂ ell => (f j).coeff l) hx2
        change (colPoly q q h x.val j).coeff l=(0:Polynomial ℂ).coeff _ at he
        rw [colPoly_coeff,dif_pos hl,coeff_zero] at he
        have hi : colOffset q q h ⟨l,hl⟩ = k :=
          Fin.ext (by unfold l colOffset; simp; omega)
        rwa [hi] at he
      · let i : Fin (K-(q+q)) := ⟨k.val-(q+q),by omega⟩
        have eq : colOffset (q+q) (K-(q+q)) (by omega) i=k :=
          Fin.ext (by unfold colOffset i; simp; omega)
        have hzero := congrFun (congrFun hx i) j
        change x.val (colOffset (q+q) (K-(q+q)) _ i) j=0 at hzero
        rwa [eq] at hzero
  have hdim : Module.finrank ℂ (LinearMap.range D)+Module.finrank ℂ (LinearMap.ker D)=K*ell :=
    (LinearMap.finrank_range_add_finrank_ker D).trans (finrank_cols ℂ K ell)
  have hb : Module.finrank ℂ (LinearMap.ker D)≤(K-(q+q))*ell :=
    (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_cols ℂ (K-(q+q)) ell)
  have hsplit : K*ell=2*m+(K-(q+q))*ell := by
    have hh : (q+q)*ell=2*m := by simp [m,hv,Nat.add_mul,two_mul,Nat.mul_comm q ell]
    rw [← hh,← Nat.add_mul,Nat.add_sub_of_le h]
  have hlo : 2*m≤Module.finrank ℂ (LinearMap.range D) := by omega
  have hcodim : Module.finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ))=2*m := by simp [two_mul]
  refine ⟨t,z,ht,ht0,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [hcodim]
  refine Nat.le_antisymm ?_ hlo
  have hle := Submodule.finrank_le (LinearMap.range D)
  change Module.finrank ℂ (LinearMap.range D) ≤ Module.finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ)) at hle
  rwa [hcodim] at hle

#print axioms short_bin_eval_zero
#print axioms paired_lit_div_surj
end
end RectangularH3.FirstAxes.SixOne
