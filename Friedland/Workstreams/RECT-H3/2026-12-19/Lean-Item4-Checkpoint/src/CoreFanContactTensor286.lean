import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Finite

/-! Exact rank comparison for the true contact tensor on one configuration. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct

theorem fan_contact_tensor_upper286
    {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (e : U →ₗ[K] V) (he : Function.Injective e)
    (A : Submodule K U) (M : Submodule K V)
    (hExt : ∀ a : Module.Dual K U, A.map a = ⊥ →
      ∃ b : Module.Dual K V, M.map b = ⊥ ∧ b.comp e = a) :
    finrank K M + finrank K U ≤ finrank K A + finrank K V := by
  let q := (LinearMap.range e).mkQ.domRestrict M
  have hInter : ∀ x, e x ∈ M → x ∈ A := by
    intro x hx
    by_contra h
    obtain ⟨a, ha, haA⟩ :=
      A.exists_dual_map_eq_bot_of_notMem h inferInstance
    obtain ⟨b, hb, heq⟩ := hExt a haA
    have hz : b (e x) = 0 := by
      have hz' : b (e x) ∈ M.map b := ⟨e x, hx, rfl⟩
      simpa [hb] using hz'
    exact ha (by simpa [← heq] using hz)
  let u : LinearMap.ker q →ₗ[K] V := M.subtype.comp (LinearMap.ker q).subtype
  let t : LinearMap.ker q →ₗ[K] LinearMap.range e := u.codRestrict _ (by
    intro x
    have hx := LinearMap.mem_ker.mp x.property
    change (LinearMap.range e).mkQ (u x) = 0 at hx
    simpa using hx)
  let d := (LinearEquiv.ofInjective e he).symm
  have hde (x : LinearMap.ker q) : e (d (t x)) = u x := by
    exact congrArg Subtype.val (d.symm_apply_apply (t x))
  let i : LinearMap.ker q →ₗ[K] A := (d.toLinearMap.comp t).codRestrict A (by
    intro x
    apply hInter
    change e (d (t x)) ∈ M
    rw [hde]
    exact x.val.property)
  have hk : finrank K (LinearMap.ker q) ≤ finrank K A :=
    LinearMap.finrank_le_finrank_of_injective (f := i) (by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      have hh := congrArg (fun a : A => e a.1) h
      change e (d (t x)) = e (d (t y)) at hh
      simpa [u, hde] using hh)
  have hq := q.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range q)
  have hquot := (LinearMap.range e).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj he] at hquot
  omega

theorem fan_contact_tensor_lower286
    {K Y Z W : Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (M : Submodule K Y) (q : Y →ₗ[K] Z) (u : W →ₗ[K] M)
    (hinj : Function.Injective u) (hzero : ∀ w, q (u w : Y) = 0)
    (hsurj : Function.Surjective (q.domRestrict M)) :
    finrank K Z + finrank K W ≤ finrank K M := by
  let v : W →ₗ[K] LinearMap.ker (q.domRestrict M) :=
    u.codRestrict _ hzero
  have hi : Function.Injective v := fun _ _ h => hinj (congrArg Subtype.val h)
  have hk := LinearMap.finrank_le_finrank_of_injective (f := v) hi
  have hr := (q.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  omega

theorem fan_contact_tensor_actual_lower286
    {K Z S Q I O : Type*} [Field K] [Fintype I]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (M : Submodule K (Z ⊗[K] S))
    (q : Z →ₗ[K] Q) (f : I → Z) (coords : I → Module.Dual K Z)
    (hf : ∀ i, q (f i) = 0)
    [DecidableEq I] (hcoords : ∀ i j, coords i (f j) = if i = j then 1 else 0)
    (J : I → Submodule K S) (Zo : O → Submodule K Z) (Jo : O → Submodule K S)
    (hsel : ∀ i (s : J i), f i ⊗ₜ[K] (s : S) ∈ M)
    (hout : ∀ i (z : Zo i) (s : Jo i), (z : Z) ⊗ₜ[K] (s : S) ∈ M)
    (hspan : (⨆ i, Jo i) = ⊤)
    (hcover : ∀ i, Function.Surjective (q.domRestrict (Zo i))) :
    finrank K Q * finrank K S + ∑ i, finrank K (J i) ≤ finrank K M := by
  classical
  let b : (∀ i, J i) →ₗ[K] Z ⊗[K] S :=
    ∑ i, (TensorProduct.mk K Z S (f i)).comp ((J i).subtype.comp (LinearMap.proj i))
  have hb (x : ∀ i, J i) : b x = ∑ i, f i ⊗ₜ[K] (x i : S) := by
    simp [b]
  let u := b.codRestrict M (by intro x; rw [hb]; exact M.sum_mem fun i _ => hsel i (x i))
  let qt : Z ⊗[K] S →ₗ[K] Q ⊗[K] S := TensorProduct.map q LinearMap.id
  have hzero (x : ∀ i, J i) : qt (u x : Z ⊗[K] S) = 0 := by
    change qt (b x) = 0
    simp [qt, hb, hf]
  have hinj : Function.Injective u := by
    intro x y h
    funext i
    apply Subtype.ext
    let get : Z ⊗[K] S →ₗ[K] S := (TensorProduct.lid K S).toLinearMap.comp
      (TensorProduct.map (coords i) LinearMap.id)
    have hx (z : ∀ i, J i) : get (b z) = (z i : S) := by
      rw [hb, map_sum]
      simp [get, hcoords]
    exact (hx x).symm.trans ((congrArg get (congrArg Subtype.val h)).trans (hx y))
  have hsurj : Function.Surjective (qt.domRestrict M) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hspan, Submodule.map₂_iSup_right]
    apply iSup_le
    intro i
    apply Submodule.map₂_le.mpr
    intro z _ s hs
    obtain ⟨x,hx⟩ := hcover i z
    exact ⟨⟨(x : Z) ⊗ₜ[K] s, hout i x ⟨s, hs⟩⟩, by
      simpa [qt] using (congrArg (fun z : Q => z ⊗ₜ[K] s) hx)⟩
  simpa [Module.finrank_pi_fintype] using fan_contact_tensor_lower286 M qt u hinj hzero hsurj

theorem fan_contact_tensor_coords286
    {K Z I : Type*} [Field K] [AddCommGroup Z] [Module K Z]
    [DecidableEq I] {f : I → Z} (h : LinearIndependent K f) :
    ∃ coords : I → Module.Dual K Z,
      ∀ i j, coords i (f j) = if i = j then 1 else 0 := by
  let a := Finsupp.linearCombination K f
  have ha : LinearMap.ker a = ⊥ := linearIndependent_iff_ker.mp h
  obtain ⟨v,hv⟩ := a.exists_leftInverse_of_injective ha
  refine ⟨fun i => (Finsupp.lapply i).comp v, fun i j => ?_⟩
  have hj : v (f j) = Finsupp.single j 1 := by
    simpa [a] using congrArg (fun p : ((I →₀ K) →ₗ[K] (I →₀ K)) => p (Finsupp.single j 1)) hv
  simp [hj, Finsupp.single_apply, eq_comm]

theorem fan_contact_tensor_compare286
    {g H w m r c nu sigma p d : ℝ}
    (he : p = g + w)
    (hlower : g * H + w * m ≤ d)
    (hupper : d + nu + sigma + c * H ≤ r * m + p * H) :
    (c-w)*H ≤ (r-w)*m-nu-sigma := by
  rw [he] at hupper
  nlinarith only [hlower,hupper]

theorem fan_contact_tensor_full_compare286
    {g H w m r c nu sigma p pZ E d dP : ℝ}
    (hpZ : pZ = g + w) (hE : E = pZ + H) (hbranch : p = c ∨ p = pZ)
    (hlower : g * H + w * m ≤ d)
    (hupper : d + p * H ≤ dP + pZ * H)
    (hactual : dP + nu + sigma + (c-p)*(E-p) = r*m) :
    (c-w)*H ≤ (r-w)*m-nu-sigma := by
  apply fan_contact_tensor_compare286 hpZ hlower
  rcases hbranch with hp | hp
  · rw [hp] at hupper hactual
    nlinarith only [hupper,hactual]
  · rw [hp] at hupper hactual
    rw [hE] at hactual
    nlinarith only [hupper,hactual]

#print axioms fan_contact_tensor_upper286
#print axioms fan_contact_tensor_lower286
#print axioms fan_contact_tensor_compare286
#print axioms fan_contact_tensor_actual_lower286
#print axioms fan_contact_tensor_coords286
#print axioms fan_contact_tensor_full_compare286
end RectangularH3.FortyEight.SmallWide
