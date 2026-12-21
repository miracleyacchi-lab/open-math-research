import SharedSpineScalarPhysicalFactoredRoster
import SharedSpineScalarRawProductRoster
import SharedSpineScalarOldGraphCoordinates
import SharedSpineActualPhysicalQLiteralRaw
import SharedSpineScalarRealizesAllGraphs
import SharedSpineActualOldEq3JointRelink1159

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap TensorProduct MvPolynomial
open scoped TensorProduct

/-- The exact fixed-P Q frame is realized by one complete physical
scalar-extended original roster, as actual literal raw pair kernels.
The existing same core tensor rows are consumed with their factored
core roster, and literal Eq.(3) and pencil frames at this same point. -/
theorem actual_full_scalar_Q_raw_reference
    {a b r b₀ k f d : ℕ} {D B I C₀ : Type}
    [Fintype D] [DecidableEq D] [DecidableEq B] [Fintype I] [DecidableEq I]
    (hfd : f ≤ d) (batch : Fin k → B) (row : B ↪ I)
    (lam : Fin k → ℂ)
    (hsep : ∀ i j, batch j = batch i → j ≠ i → lam j ≠ lam i)
    (N : Matrix (ReserveY b₀ k) (ReserveY b₀ k) ℂ) (hN : IsUnit N)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) ℂ)
    (L : Fin k → Matrix (Fin k) (Fin f) ℂ)
    (F : I → (Fin b₀ → ℂ) →ₗ[ℂ] ((Fin b₀ → ℂ) × (D → ℂ)))
    (split : ∀ j : Fin k, Fin f ⊕ {l : I // l ≠ row (batch j)} ≃ Fin d)
    (hLeft : ∀ j t, split j (.inl t) = Fin.castLE hfd t)
    (hH : ∀ i : Fin k, LinearIndependent ℂ (fun t y => H i (.inl y) t))
    (hPencil : ∀ i (φ : Dual ℂ ((Fin b₀ → ℂ) × (D → ℂ))),
      φ ∈ Submodule.span ℂ (Set.range (affineOldCoreCovector H i)) ↔
      ∀ y, φ (F (row (batch i)) y - lam i • ((LinearMap.inl ℂ (Fin b₀ → ℂ) (D → ℂ)) y)) = 0)
    (hCross : ∀ (j : Fin k) (g : B), g ≠ batch j →
      LinearIndependent ℂ (Sum.elim (fun l : Fin d => fun y => H j (.inl y) l)
        (fun t : {i : Fin k // batch i = g} × Fin f => fun y => H t.1.val (.inl y) (Fin.castLE hfd t.2))))
    (xc : C₀ → Option I → ℂ) (yc : C₀ → Fin b₀ → ℂ)
    (hCore : Function.Surjective (scalarTangentPreRaw (LinearMap.inl ℂ (Fin b₀ → ℂ) (D → ℂ)) F))
    (hc : LinearIndependent ℂ (fun i => xc i ⊗ₜ[ℂ] yc i))
    (hcSpan : Submodule.span ℂ (Set.range (fun i => xc i ⊗ₜ[ℂ] yc i)) =
      LinearMap.ker (scalarTangentPreRaw (LinearMap.inl ℂ (Fin b₀ → ℂ) (D → ℂ)) F))
    (eA : (Option I → ℂ) ≃ₗ[ℂ] (Fin a → ℂ))
    (eB : ((Fin b₀ → ℂ) × (Fin k → ℂ)) ≃ₗ[ℂ] (Fin b → ℂ))
    (er : Fin r ≃ C₀ ⊕ (I × Fin k))
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) ℂ)
    (hQ : eval (fun t => fullNormalAffineFrame b₀ k f d hfd batch N H L t.1 t.2.1 t.2.2) Q ≠ 0) :
    ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (mark : Fin k ↪ Fin r)
      (C : Matrix (ReserveY b₀ k ⊕ D) (Fin a × Fin b) ℂ)
      (Frame : Fin k → Matrix (Fin a × Fin b) (Fin f) ℂ),
      (∀ i, Function.Injective (Frame i).mulVec) ∧
      (∀ i, LinearMap.range (Frame i).mulVecLin =
        LinearMap.ker (rawPairNormalConstraint x y (mark i)).mulVecLin) ∧
      (∀ i j l, (C * Frame i) j l = fullNormalAffineFrame b₀ k f d hfd batch N H L i j l) ∧
      eval (fun t => (C * Frame t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let cInf : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let U := (Fin b₀ → ℂ) × (D → ℂ)
  let W := U × (Fin k → ℂ)
  let owner := row ∘ batch
  let F₀ := LinearMap.inl ℂ (Fin b₀ → ℂ) (D → ℂ)
  let H' (i : Fin k) := affineOldCoreCovector H i ∘ split i
  let tail (i j : Fin k) (a : Fin f) := L i j a
  have hsep' (i j : Fin k) (he : owner j = owner i) (hne : j ≠ i) : lam j ≠ lam i :=
    hsep i j (row.injective he) hne
  have hHI (i : Fin k) : LinearIndependent ℂ (affineOldCoreCovector H i) := by
    let D₀ : (Fin b₀ → ℂ) →ₗ[ℂ] Dual ℂ (Fin b₀ → ℂ) :=
      Fintype.linearCombination ℂ (fun j : Fin b₀ => (LinearMap.proj j : (Fin b₀ → ℂ) →ₗ[ℂ] ℂ))
    have hD₀eval (a : Fin b₀ → ℂ) : D₀ a = fixedPCovectorOfRow a := by
      apply LinearMap.ext
      intro y
      simp only [D₀,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,LinearMap.proj_apply,fixedPCovectorOfRow_apply,dotProduct]
    have hD₀ : Function.Injective D₀ := by
      intro a b he
      funext t
      have h := DFunLike.congr_fun he (Pi.single t 1)
      rw [hD₀eval,hD₀eval] at h
      simpa only [fixedPCovectorOfRow_apply,dotProduct_single,mul_one] using h
    apply LinearIndependent.of_comp F₀.dualMap
    have h' : (F₀.dualMap ∘ affineOldCoreCovector H i) =
        D₀ ∘ (fun l y => H i (.inl y) l) := by
      funext j
      change (affineOldCoreCovector H i j).comp F₀ = D₀ (fun y => H i (.inl y) j)
      rw [hD₀eval]
      exact affineOldCoreCovector_comp_first H i j
    rw [h']
    exact (hH i).map' D₀ (LinearMap.ker_eq_bot.mpr hD₀)
  have hPencil' (i : Fin k) (φ : Dual ℂ U) :
      φ ∈ Submodule.span ℂ (Set.range (H' i)) ↔
        ∀ y, φ (F (owner i) y - lam i • F₀ y) = 0 := by
    have he : Set.range (H' i) = Set.range (affineOldCoreCovector H i) := by
      rw [show H' i = affineOldCoreCovector H i ∘ split i from rfl,
        Set.range_comp,(split i).surjective.range_eq,Set.image_univ]
    rw [he]
    exact hPencil i φ
  obtain ⟨mu,v,hGraph⟩ := scalar_realizes_all_prescribed_normal_graphs F₀ F owner lam H' tail hsep'
    (fun i => (hHI i).comp _ (split i).injective) hPencil'
    (affine_normal_eq3_supplies_scalar_joint hfd batch row H split hLeft hH hCross)
  let Q₀ := scalarRow F₀ (fun j : Fin k => (0, (Pi.single j 1 : Fin k → ℂ)))
  let Q' := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
  let Φ₀ := scalarTangentPreRaw Q₀ Q'
  obtain ⟨X,Y,hLI,hSpan,hMark⟩ := scalar_physical_factored_full_roster F₀ F owner lam mu v xc yc hc hcSpan
  let j₀ (i : Fin k) : Fin r := er.symm (.inr (owner i,i))
  let mark : Fin k ↪ Fin r := ⟨j₀,fun i j hij => congrArg (fun t : I × Fin k => t.2)
    (Sum.inr.inj (er.symm.injective hij))⟩
  have hSpan' : Submodule.span ℂ (Set.range (fun i => X (er i) ⊗ₜ[ℂ] Y (er i))) = LinearMap.ker Φ₀ := by
    rw [← hSpan]
    congr 1
    rw [show (fun i => X (er i) ⊗ₜ[ℂ] Y (er i)) = (fun i => X i ⊗ₜ[ℂ] Y i) ∘ er from rfl,
      Set.range_comp,er.surjective.range_eq,Set.image_univ]
  obtain ⟨Φ,hΦ,hR,hT⟩ := scalar_physical_product_roster_raw_readback eA eB Φ₀
    (scalar_physical_full_surjective F₀ F owner lam mu v hCore)
    (X ∘ er) (Y ∘ er) hSpan' mark
  obtain ⟨C,bC⟩ := scalar_full_normal_graph_old_Q_coordinates (D := D) hfd batch N hN H L
  let col (i : Fin k) := scalarFullNormalGraphColumn hfd batch H L i
  let T (i : Fin k) := Fintype.linearCombination ℂ (col i)
  have hCol (i : Fin k) (l : Fin f) :
      col i l = (H' i (.inl l)).coprod
        (∑ j : Fin k, (if owner j = owner i then 0 else tail i j l) • LinearMap.proj j) := by
    simp only [col,scalarFullNormalGraphColumn,H',Function.comp_apply,hLeft,
      affineOldCoreCovector,owner,tail]
    congr 2
    · apply LinearMap.ext
      intro z
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.proj_apply, fixedPCovectorOfRow_apply, dotProduct]
    · apply LinearMap.ext
      intro z
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.proj_apply, fixedPCovectorOfRow_apply, dotProduct]
    · funext j
      by_cases h : batch j = batch i
      · simp [h]
      · have h' : row (batch j) ≠ row (batch i) := fun he => h (row.injective he)
        simp [h,h']
  have hTF (i : Fin k) : Function.Injective (T i) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    change (∑ j, a j • col i j) = 0 at ha
    have hi := (hHI i).comp (fun l => Fin.castLE hfd l) (Fin.castLE_injective hfd)
    have hz : (∑ j, a j • (affineOldCoreCovector H i ∘ fun l => Fin.castLE hfd l) j) = 0 := by
      apply LinearMap.ext
      intro y
      have h := DFunLike.congr_fun ha (y, (0 : Fin k → ℂ))
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,hCol,
        LinearMap.coprod_apply,map_zero,add_zero,H',Function.comp_apply,hLeft] using h
    funext j
    exact (Fintype.linearIndependent_iff.mp hi a hz) j
  have hTR (i : Fin k) : LinearMap.range (T i) =
      ((LinearMap.range (pairDLinear (eA (X (er (mark i)))) (eB (Y (er (mark i)))))).map Φ).dualAnnihilator := by
    change LinearMap.range (T i) =
      ((LinearMap.range (pairDLinear (((eA : _ → _) ∘ X ∘ er) (mark i))
        (((eB : _ → _) ∘ Y ∘ er) (mark i)))).map Φ).dualAnnihilator
    rw [hT i]
    have hm : er (mark i) = .inr (owner i,i) := er.apply_symm_apply _
    simp only [Function.comp_apply,hm,(hMark i).1,(hMark i).2]
    rw [hGraph i,Fintype.range_linearCombination]
    congr 2
    funext l
    exact hCol i l
  have hQ' : eval (fun t => C (T t.1 (Pi.single t.2.2 1)) t.2.1) Q ≠ 0 := by
    simpa only [T,Fintype.linearCombination_apply_single,one_smul,col,bC] using hQ
  obtain ⟨P,A,hi,hr,hcal,hQQ⟩ := physical_Q_reference_literal_raw_normal_kernel
    (eA ∘ X ∘ er) (eB ∘ Y ∘ er) mark Φ hΦ hR T hTF hTR C Q hQ'
  refine ⟨_,_,mark,P,A,hi,hr,?_,hQQ⟩
  intro i j l
  rw [hcal]
  simpa only [T,Fintype.linearCombination_apply_single,one_smul,col] using bC i j l

#print axioms actual_full_scalar_Q_raw_reference
end RectangularH3.SharedSpine.Literal
