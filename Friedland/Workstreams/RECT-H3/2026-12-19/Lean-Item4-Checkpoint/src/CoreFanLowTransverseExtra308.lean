import FortyEightRowMinor
import ContactOpen
import LinkedProjection28
import KernelOrbit28
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix LinearMap Module
open RectangularH3.Contact
set_option linter.unusedSectionVars false
noncomputable section

variable {R D V W T : Type*} [Fintype R] [Fintype V] [Fintype W]
  {n : ℕ}

private theorem generic_rename287 {K σ : Type*} [Field K]
    (e : Equiv.Perm σ) {P : (σ → K) → Prop} (h : Generic P) :
    Generic (fun x => P (x ∘ e)) := by
  obtain ⟨p,hp,hf⟩ := h
  refine ⟨rename e p, ?_, fun x hx => hf _ (by simpa only [eval_rename] using hx)⟩
  exact fun h => hp ((rename_injective _ e.injective) (by simpa using h))

private theorem generic_independent_cols287 {K σ : Type*} [Field K]
    (A : Matrix W (Fin n) (MvPolynomial σ K))
    (seed : ∃ x, LinearIndependent K (A.map (eval x)).col) :
    Generic (fun x => LinearIndependent K (A.map (eval x)).col) := by
  classical
  obtain ⟨z,hz⟩ := seed
  obtain ⟨rows,hrows⟩ := nonzero_row_minor (A.map (eval z)) hz
  let P := (A.submatrix rows _root_.id).det
  have evalP (x : σ → K) : eval x P = ((A.map (eval x)).submatrix rows _root_.id).det := by
    rw [show P = _ from rfl, RingHom.map_det]
    rfl
  refine ⟨P, ?_, fun x hx => ?_⟩
  · intro h
    have H := evalP z
    rw [h,map_zero] at H
    exact hrows H.symm
  · let p : (W → K) →ₗ[K] (Fin n → K) := LinearMap.pi fun i => LinearMap.proj (rows i)
    exact LinearIndependent.of_comp p
      (Matrix.linearIndependent_cols_of_det_ne_zero ((evalP x) ▸ hx))

private theorem independent_of_same_kernel287 {K E F G : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup G] [Module K G]
    (A : E →ₗ[K] F) (B : E →ₗ[K] G) (hAB : ker A = ker B) (s : Fin n → E)
    (h : LinearIndependent K (A ∘ s)) : LinearIndependent K (B ∘ s) := by
  rw [linearIndependent_iff'] at h ⊢
  intro t c hz
  apply h t c
  simp only [Function.comp_apply] at hz ⊢
  simp_rw [← map_smul, ← map_sum] at hz ⊢
  exact LinearMap.mem_ker.mp (hAB ▸ LinearMap.mem_ker.mpr hz)

def relabelExtra308 (e : Equiv.Perm R) : Equiv.Perm ((R × D) ⊕ T) :=
  (Equiv.prodCongr e (Equiv.refl D)).sumCongr (Equiv.refl T)

def secondMarkExtra308 (ax : V → D) (x : ((R × D) ⊕ T) → ℂ) (i : R) : V → ℂ :=
  fun j => x (.inl (i,ax j))

/-- Genuine low contact second-arm transversality on a common original
mark chart. The tested kernel is the actual projected contact space
plus the radial line, not a freely parameterized replacement. Every
selected list of other labels is tested on a single principal open. -/
theorem fan_low_second_mark_transverse_extra308 [DecidableEq R]
    {Rows : R → Type*} [∀ i, Fintype (Rows i)]
    (ax : V → D) (Q : ∀ i, Matrix (Rows i) V (MvPolynomial ((R × D) ⊕ T) ℂ))
    (P : (((R × D) ⊕ T) → ℂ) → R → Submodule ℂ (V → ℂ))
    (good : (((R × D) ⊕ T) → ℂ) → Prop) (hg : Generic good)
    (hker : ∀ x, good x → ∀ i, ker ((Q i).map (eval x)).mulVecLin = P x i)
    (hsym : ∀ x e i, good x → good (x ∘ relabelExtra308 e) →
      P (x ∘ relabelExtra308 e) i = P x (e i))
    (hspan : ∀ x, good x →
      Submodule.span ℂ (Set.range (secondMarkExtra308 ax x)) = ⊤)
    (hrad : ∀ x, good x → ∀ i, secondMarkExtra308 ax x i ∈ P x i)
    (hsmall : ∀ x, good x → ∀ i, n + finrank ℂ (P x i) ≤ Fintype.card V) :
    Generic (fun x => good x ∧ ∀ i (t : Fin n ↪ {j : R // j ≠ i}),
      LinearIndependent ℂ (fun q => ((Q i).map (eval x)).mulVecLin
        (secondMarkExtra308 ax x (t q).val))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have ho : Generic (fun x => ∀ e : Equiv.Perm R, good (x ∘ relabelExtra308 e)) :=
    generic_forall (fun e => generic_rename287 (relabelExtra308 e) hg)
  obtain ⟨z,hz⟩ := (hg.and ho).nonempty
  refine hg.and (generic_forall (fun i => generic_forall (fun t => ?_)))
  let M (u : ((R × D) ⊕ T) → ℂ) := ((Q i).map (eval u)).mulVecLin
  let y (u : ((R × D) ⊕ T) → ℂ) := secondMarkExtra308 ax u
  have hdim : n ≤ finrank ℂ (range (M z)) := by
    have h := (M z).finrank_range_add_finrank_ker
    rw [show ker (M z) = P z i from hker z hz.1 i, Module.finrank_fintype_fun_eq_card] at h
    exact Nat.le_of_add_le_add_right ((hsmall z hz.1 i).trans h.symm.le)
  have hsz : Submodule.span ℂ (Set.range (M z ∘ y z)) = range (M z) := by
    rw [Set.range_comp, ← Submodule.map_span, hspan z hz.1, Submodule.map_top]
  have hrem :
      Submodule.span ℂ (Set.range (fun j : {j : R // j ≠ i} => M z (y z j.val))) =
        range (M z) := by
    rw [← hsz]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j,rfl⟩
      exact ⟨j.val,rfl⟩
    · rintro _ ⟨j,rfl⟩
      by_cases h : j = i
      · subst j
        have hv : y z i ∈ ker (M z) := by
          rw [hker z hz.1 i]
          exact hrad z hz.1 i
        change M z (y z i) ∈ _
        rw [mem_ker.mp hv]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j,h⟩,rfl⟩
  have hsize : n ≤ finrank ℂ
      (Submodule.span ℂ (Set.range (fun j : {j : R // j ≠ i} => M z (y z j.val)))) := by
    rw [hrem]
    exact hdim
  obtain ⟨s,hs⟩ := get_independent (fun j : {j : R // j ≠ i} => M z (y z j.val)) hsize
  let val : {j : R // j ≠ i} ↪ R := Function.Embedding.subtype _
  let F : Option (Fin n) → R := fun q => Option.elim q i (val ∘ t)
  let G : Option (Fin n) → R := fun q => Option.elim q i (val ∘ s)
  have opt_inj (u : Fin n ↪ {j : R // j ≠ i}) :
      Function.Injective (fun q : Option (Fin n) => Option.elim q i (val ∘ u)) := by
    intro a b h
    cases a with
    | none => cases b with
      | none => rfl
      | some b => exact ((u b).property h.symm).elim
    | some a => cases b with
      | none => exact ((u a).property h).elim
      | some b => exact congrArg some ((val.injective.comp u.injective) h)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair F G (opt_inj t) (opt_inj s)
  have hei : e i = i := he none
  have het (q : Fin n) : e (t q).val = (s q).val := he (some q)
  let z' := z ∘ relabelExtra308 e
  have hk : ker (M z) = ker (M z') := by
    rw [show ker (M z) = P z i from hker z hz.1 i,
      show ker (M z') = P z' i from hker z' (hz.2 e) i,
      hsym z e i hz.1 (hz.2 e),hei]
  have hs' : LinearIndependent ℂ (fun q => M z' (y z' (t q).val)) := by
    have hy : (fun q => y z' (t q).val) = fun q => y z (s q).val := by
      funext q j
      change z (.inl (e (t q).val,ax j)) = z (.inl ((s q).val,ax j))
      rw [het]
    have h := independent_of_same_kernel287 (M z) (M z') hk (fun q => y z (s q).val) hs
    have heq : (fun q => M z' (y z' (t q).val)) = M z' ∘ (fun q => y z (s q).val) :=
      congrArg (fun v : Fin n → V → ℂ => M z' ∘ v) hy
    exact heq.symm ▸ h
  let A : Matrix (Rows i) (Fin n) (MvPolynomial ((R × D) ⊕ T) ℂ) :=
    Matrix.of fun w q => ∑ j : V, Q i w j * X (.inl ((t q).val, ax j))
  have hA (x : ((R × D) ⊕ T) → ℂ) : (A.map (eval x)).col =
      fun q => M x (y x (t q).val) := by
    funext q w
    simp [A,M,y,secondMarkExtra308,Matrix.mulVec,dotProduct,Matrix.map_apply]
  exact (generic_independent_cols287 A ⟨z', (hA z').symm ▸ hs'⟩).mono
    (fun x hx => hA x ▸ hx)

#print axioms fan_low_second_mark_transverse_extra308
end
end RectangularH3.FortyEight.SmallWide
