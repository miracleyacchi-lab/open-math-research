import SixOneLiteralBins138

/-! Exact independence of the positioned two-bin evaluations in the odd
SIX_ONE underfull range. Rank is a consequence of an actual injective
tail-coordinate map on the kernel, not a slot count. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {K ell m : ℕ}

theorem finrank_cols (F : Type*) [Field F] (K ell : ℕ) :
    Module.finrank F (Cols F K ell)=K*ell := by
  simp [Cols,Module.finrank_pi_fintype]

theorem placedTests_kernel_bound (q : ℕ) (long : Bool)
    (h : q+secondWidth q long≤K) (t : Fin m → F) (z : Fin m → Fin ell → F)
    {d : ℕ} (A : pairedEvalKernel t z q long →ₗ[F] (Fin d → F))
    (hA : Function.Injective A) :
    Module.finrank F (LinearMap.ker (twoPlacedTests q long h t z)) ≤
      d+(K-(q+secondWidth q long))*ell := by
  let N := q+secondWidth q long
  let D := twoPlacedTests q long h t z
  let P : LinearMap.ker D →ₗ[F] pairedEvalKernel t z q long :=
    ((pairPoly q long h).comp (LinearMap.ker D).subtype).codRestrict _
      (twoPlacedTests_ker q long h t z)
  let U : LinearMap.ker D →ₗ[F] Cols F (K-N) ell :=
    LinearMap.pi fun i =>
      (LinearMap.proj (colOffset N (K-N) (by omega) i) :
        Cols F K ell →ₗ[F] (Fin ell → F)).comp (LinearMap.ker D).subtype
  let C := (A.comp P).prod U
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxP : P x=0 := hA (by rw [map_zero]; exact congrArg Prod.fst hx)
    have hxPP : pairPoly q long h x.val=0 := congrArg Subtype.val hxP
    have hxU : U x=0 := congrArg Prod.snd hx
    apply Subtype.ext
    funext k j
    by_cases hk : k.val<N
    · exact pairPoly_prefix_zero q long h x.val hxPP k hk j
    · let i : Fin (K-N) := ⟨k.val-N,by omega⟩
      have hidx : colOffset N (K-N) (by omega) i=k := Fin.ext (by unfold colOffset i; simp; omega)
      have hzero := congrFun (congrFun hxU i) j
      change x.val (colOffset N (K-N) _ i) j=0 at hzero
      rwa [hidx] at hzero
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [D,N,finrank_cols,Module.finrank_pi_fintype] using hr

def placedLong {ell : ℕ} (v : Fin ell) : Bool := decide (ell<v.val+v.val)

theorem placed_bin_arithmetic (q : ℕ) (v : Fin ell) (hv : 0<v.val) :
    let long := placedLong v
    let N := q+secondWidth q long
    let d := ell-tailCut v long
    (long=true → ell≤v.val+v.val) ∧ d<ell ∧ N*ell=2*(ell*q+v.val)+d := by
  dsimp only
  cases h : placedLong v
  · have hh : v.val+v.val≤ell := by simpa [placedLong] using h
    simp only [Bool.false_eq_true, false_implies, true_and, secondWidth, tailCut,
      if_false]
    have hsum : ell-(v.val+v.val)+(v.val+v.val)=ell := Nat.sub_add_cancel hh
    simp only [Nat.add_zero,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_comm ell q]
    omega
  · have hh : ell<v.val+v.val := by simpa [placedLong] using h
    have hi := v.isLt
    simp only [true_implies, secondWidth, tailCut, if_true]
    have hc : v.val+v.val-ell≤ell := by omega
    have hsum : ell-(v.val+v.val-ell)+(v.val+v.val-ell)=ell := Nat.sub_add_cancel hc
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_comm ell q]
    omega

theorem placed_underfull_fits (q : ℕ) (v : Fin ell) (hv : 0<v.val)
    (hbudget : 2*(ell*q+v.val)≤K*ell) :
    q+secondWidth q (placedLong v)≤K := by
  obtain ⟨_,hlt,hm⟩ := placed_bin_arithmetic q v hv
  by_contra! he
  have hlo := Nat.mul_le_mul_right ell (show K+1≤q+secondWidth q (placedLong v) by omega)
  rw [Nat.add_mul,Nat.one_mul,hm] at hlo
  omega

variable [NeZero ell]

theorem paired_lit_surj (q : ℕ) (v : Fin ell) (hq : 0<q) (hv : 0<v.val)
    (hbudget : 2*(ell*q+v.val)≤K*ell) (hR : ChosenRootRoster v q) :
    ∃ (t : Fin (ell*q+v.val) → ℂ) (z : Fin (ell*q+v.val) → Fin ell → ℂ),
      Function.Injective t ∧ (∀ i,t i≠0) ∧
      Function.Surjective
        (twoPlacedTests q (placedLong v) (placed_underfull_fits q v hv hbudget) t z) := by
  obtain ⟨u,t,z,c,hu,ht,ht0,hc,hdet,hrow⟩ := hR
  let long := placedLong v
  let m := ell*q+v.val
  let N := q+secondWidth q long
  let d := ell-tailCut v long
  obtain ⟨hh,_,hNd⟩ := placed_bin_arithmetic q v hv
  change N*ell=2*m+d at hNd
  let hN : N≤K := placed_underfull_fits q v hv hbudget
  obtain ⟨E⟩ := paired_eval_H_equiv v u q long t z ht c hc hq hu hdet hrow
  let A := (tailMap v u q long).comp E.symm.toLinearMap
  have hA : Function.Injective A := (tailMap_injective v u hq hu long hh).comp E.symm.injective
  let D := twoPlacedTests q long hN t z
  have hbound : Module.finrank ℂ (LinearMap.ker D)≤ d+(K-N)*ell :=
    placedTests_kernel_bound q long hN t z A hA
  have hdim : Module.finrank ℂ (LinearMap.range D)+Module.finrank ℂ (LinearMap.ker D)=K*ell :=
    (LinearMap.finrank_range_add_finrank_ker D).trans (finrank_cols ℂ K ell)
  have hsplit : K*ell=N*ell+(K-N)*ell := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hN]
  have hlo : 2*m≤Module.finrank ℂ (LinearMap.range D) := by omega
  have hcodim : Module.finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ))=2*m := by
    simp [two_mul]
  refine ⟨t,z,ht,ht0,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [hcodim]
  apply Nat.le_antisymm _ hlo
  have hle := Submodule.finrank_le (LinearMap.range D)
  change Module.finrank ℂ (LinearMap.range D) ≤ Module.finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ)) at hle
  rwa [hcodim] at hle

#print axioms placedTests_kernel_bound
#print axioms placed_bin_arithmetic
#print axioms paired_lit_surj
end
end RectangularH3.FirstAxes.SixOne
