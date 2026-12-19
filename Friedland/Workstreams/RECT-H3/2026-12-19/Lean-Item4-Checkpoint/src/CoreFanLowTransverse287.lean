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

variable {R D V W : Type*} [Fintype R] [Fintype V] [Fintype W]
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

def relabel287 (e : Equiv.Perm R) : Equiv.Perm (R × D) :=
  Equiv.prodCongr e (Equiv.refl D)

def secondMark287 (ax : V → D) (x : R × D → ℂ) (i : R) : V → ℂ :=
  fun j => x (i,ax j)

/-- Genuine low contact second-arm transversality on a common original
mark chart. The tested kernel is the actual projected contact space
plus the radial line, not a freely parameterized replacement. Every
selected list of other labels is tested on a single principal open. -/
theorem fan_low_second_mark_transverse287 [DecidableEq R]
    (ax : V → D) (Q : R → Matrix W V (MvPolynomial (R × D) ℂ))
    (P : (R × D → ℂ) → R → Submodule ℂ (V → ℂ))
    (good : (R × D → ℂ) → Prop) (hg : Generic good)
    (hker : ∀ x, good x → ∀ i, ker ((Q i).map (eval x)).mulVecLin = P x i)
    (hsym : ∀ x e i, good x → good (x ∘ relabel287 e) →
      P (x ∘ relabel287 e) i = P x (e i))
    (hspan : ∀ x, good x →
      Submodule.span ℂ (Set.range (secondMark287 ax x)) = ⊤)
    (hrad : ∀ x, good x → ∀ i, secondMark287 ax x i ∈ P x i)
    (hsmall : ∀ x, good x → ∀ i, n + finrank ℂ (P x i) ≤ Fintype.card V) :
    Generic (fun x => good x ∧ ∀ i (t : Fin n ↪ {j : R // j ≠ i}),
      LinearIndependent ℂ (fun q => ((Q i).map (eval x)).mulVecLin
        (secondMark287 ax x (t q).val))) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have ho : Generic (fun x => ∀ e : Equiv.Perm R, good (x ∘ relabel287 e)) :=
    generic_forall (fun e => generic_rename287 (relabel287 e) hg)
  obtain ⟨z,hz⟩ := (hg.and ho).nonempty
  refine hg.and (generic_forall (fun i => generic_forall (fun t => ?_)))
  let M (u : R × D → ℂ) := ((Q i).map (eval u)).mulVecLin
  let y (u : R × D → ℂ) := secondMark287 ax u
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
  let z' := z ∘ relabel287 e
  have hk : ker (M z) = ker (M z') := by
    rw [show ker (M z) = P z i from hker z hz.1 i,
      show ker (M z') = P z' i from hker z' (hz.2 e) i,
      hsym z e i hz.1 (hz.2 e),hei]
  have hs' : LinearIndependent ℂ (fun q => M z' (y z' (t q).val)) := by
    have hy : (fun q => y z' (t q).val) = fun q => y z (s q).val := by
      funext q j
      change z (e (t q).val,ax j) = z ((s q).val,ax j)
      rw [het]
    have h := independent_of_same_kernel287 (M z) (M z') hk (fun q => y z (s q).val) hs
    have heq : (fun q => M z' (y z' (t q).val)) = M z' ∘ (fun q => y z (s q).val) :=
      congrArg (fun v : Fin n → V → ℂ => M z' ∘ v) hy
    exact heq.symm ▸ h
  let A : Matrix W (Fin n) (MvPolynomial (R × D) ℂ) :=
    Matrix.of fun w q => ∑ j : V, Q i w j * X ((t q).val, ax j)
  have hA (x : R × D → ℂ) : (A.map (eval x)).col =
      fun q => M x (y x (t q).val) := by
    funext q w
    simp [A,M,y,secondMark287,Matrix.mulVec,dotProduct,Matrix.map_apply]
  exact (generic_independent_cols287 A ⟨z', (hA z').symm ▸ hs'⟩).mono
    (fun x hx => hA x ▸ hx)

/-- A polynomial frame of the literal kernel on a principal open. -/
theorem fan_kernel_frame287 {σ I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) :
    ∃ d : ℕ, ∃ U : Matrix J (Fin d) (MvPolynomial σ ℂ),
      Generic (fun x => range (U.map (eval x)).mulVecLin = ker (A.map (eval x)).mulVecLin) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨z,hz⟩ := (max_rank28 A).nonempty
  let S := ker (A.map (eval z)).mulVecLin
  let d := finrank ℂ S
  let b : Basis (Fin d) ℂ S := Module.finBasis ℂ S
  have seed (i : Fin d) : ∃ u : J → MvPolynomial σ ℂ, eval z ∘ u = (b i).val ∧
      Generic (fun x => (A.map (eval x)).mulVec (eval x ∘ u) = 0) :=
    section_at_max28 A z hz _ (b i).property
  choose u hu huv using seed
  let U : Matrix J (Fin d) (MvPolynomial σ ℂ) := Matrix.of fun j i => u i j
  have ev (x : σ → ℂ) (i : Fin d) : (U.map (eval x)).col i = eval x ∘ u i := rfl
  have hu0 : LinearIndependent ℂ (U.map (eval z)).col := by
    have h : (U.map (eval z)).col = S.subtype ∘ b :=
      funext (fun i => (ev z i).trans (hu i))
    rw [h]
    exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have hi := generic_independent_cols287 U ⟨z,hu0⟩
  have hh := generic_forall huv
  refine ⟨d,U,((max_rank28 A).and (hi.and hh)).mono ?_⟩
  rintro x ⟨hx,hind,hnull⟩
  rw [Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [ev]
    exact hnull i
  · rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hZ := (A.map (eval z)).mulVecLin.finrank_range_add_finrank_ker
    have hX := (A.map (eval x)).mulVecLin.finrank_range_add_finrank_ker
    have he : Gale.rankC (A.map (eval x)) = Gale.rankC (A.map (eval z)) :=
      le_antisymm (hz x) (hx z)
    dsimp only [Gale.rankC] at he
    change finrank ℂ (ker (A.map (eval z)).mulVecLin) = _
    omega

/-- Turn independence modulo the true projected contact space into
vanishing in the selected support, with the own radial direction fixed. -/
theorem fan_projective_second_supported_zero287 {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (Q : E →ₗ[K] F) (own x : E) (others : Fin n → E)
    (gauge : E →ₗ[K] K) (hOwn : gauge own ≠ 0) (hGauge : gauge x = 0)
    (ownKer : Q own = 0) (xKer : Q x = 0)
    (hLI : LinearIndependent K (Q ∘ others))
    (hx : x ∈ (K ∙ own) ⊔ Submodule.span K (Set.range others)) :
    x = 0 := by
  classical
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨coef,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
  have hq : ∑ i : Fin n, coef i • (Q ∘ others) i = 0 := by
    simpa only [map_add,map_sum,map_smul,ownKer,smul_zero,zero_add,Function.comp_apply] using xKer
  have hc := (linearIndependent_iff'.mp hLI) Finset.univ coef hq
  have hz : ∑ i : Fin n, coef i • others i = 0 := Finset.sum_eq_zero
    (fun i hi => by rw [hc i hi,zero_smul])
  rw [hz,add_zero,map_smul,smul_eq_mul] at hGauge
  have ha := (mul_eq_zero.mp hGauge).resolve_right hOwn
  rw [hz,ha,zero_smul,zero_add]

#print axioms fan_projective_second_supported_zero287
#print axioms fan_kernel_frame287
#print axioms fan_low_second_mark_transverse287
end
end RectangularH3.FortyEight.SmallWide
