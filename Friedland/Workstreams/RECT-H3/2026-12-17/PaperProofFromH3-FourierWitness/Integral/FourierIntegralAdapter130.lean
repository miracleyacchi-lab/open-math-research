import FourierIntegralBatch130
import FourierFullBlock130

namespace RectangularH3.FortyEight.Mixed.Integral130
open Matrix MvPolynomial Fourier129
open scoped BigOperators
noncomputable section
variable {r a b c e q : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι) (s : ι)

def batchEquiv (ek : Fin e ≃ Slices slice s)
    (lab : Slices slice s × Fin q ≃ Labels owner s) :
    Fin e × Fin q ≃ Labels owner s :=
  (Equiv.prodCongr ek (Equiv.refl _)).trans lab

def selectOf (ek : Fin e ≃ Slices slice s)
    (lab : Slices slice s × Fin q ≃ Labels owner s) : Fin e × Fin q ↪ Fin r :=
  (batchEquiv owner slice s ek lab).toEmbedding.trans (Function.Embedding.subtype _)

def colsEquiv (ek : Fin e ≃ Slices slice s)
    (lab : Slices slice s × Fin q ≃ Labels owner s) (d : Fin b) :
    BatchColV owner slice s (fun _=>d) ≃ IntegralIndex e r q d :=
  Equiv.sumCongr (Equiv.prodCongr ek.symm (Equiv.refl _))
    ((Equiv.sigmaEquivProd (Labels owner s) (Free d)).trans
      (Equiv.prodCongr (batchEquiv owner slice s ek lab).symm (Equiv.refl _)))

def embedMarks (ek : Fin e ≃ Slices slice s) (m : Marks r a b e → ℂ) :
    Raw r a b c
  | .inl p => m (.inl p)
  | .inr (t,k) => if h : slice k=s then m (.inr (t,ek.symm ⟨k,h⟩)) else 0

theorem active_placed_code (ek : Fin e ≃ Slices slice s) (m : Marks r a b e → ℂ)
    (t : Labels owner s) (k : Slices slice s) :
    Fourier129.supported owner slice (embedMarks slice s ek m) (.inr (t.val,k.val)) =
      m (.inr (t.val,ek.symm k)) := by
  simp [Fourier129.supported,keep,embedMarks,t.property,k.property]

private theorem same_x (ek : Fin e ≃ Slices slice s) (m : Marks r a b e → ℂ)
    (t : Fin r) (i : Fin a) :
    xAt (Fourier129.supported owner slice (embedMarks slice s ek m)) t i = xAt m t i := rfl

private theorem same_y (ek : Fin e ≃ Slices slice s) (m : Marks r a b e → ℂ)
    (t : Fin r) (j : Fin b) :
    yAt (Fourier129.supported owner slice (embedMarks slice s ek m)) t j = yAt m t j := rfl

set_option linter.unusedSimpArgs false in
theorem integral_adapter_entry (ek : Fin e ≃ Slices slice s)
    (lab : Slices slice s × Fin q ≃ Labels owner s) (d : Fin b)
    (z : Marks r a b e → ℂ) (i : Fin a) (j : Fin b) (k : Slices slice s)
    (col : BatchColV owner slice s (fun _=>d)) :
    ((literalBatchV owner slice s (fun _=>d)).map
      (eval (Fourier129.supported owner slice
        (embedMarks slice s ek (integralMarks (selectOf owner slice s ek lab) z)))))
        (i,j,k) col =
    literalIntegral (selectOf owner slice s ek lab) d z
      (colsEquiv owner slice s ek lab d col) (ek.symm k) j i := by
  classical
  let g := selectOf owner slice s ek lab
  let m := integralMarks g z
  let mz := Fourier129.supported owner slice (embedMarks slice s ek m)
  change ((literalBatchV owner slice s (fun _=>d)).map (eval mz)) (i,j,k) col =
    literalIntegral g d z (colsEquiv owner slice s ek lab d col) (ek.symm k) j i
  rcases col with ⟨l,t⟩|⟨t,f⟩
  · change ((literalBatchV owner slice s (fun _=>d)).map (eval mz)) (i,j,k) (.inl (l,t)) =
      literalIntegral g d z (.inl (ek.symm l,t)) (ek.symm k) j i
    by_cases h : k=l
    · subst l
      simp [literalBatchV,localLiteralBatchV,batchVelocityV,rawJac,literalIntegral,augmentedColumn,
        radial,mz,m,same_x,same_y,mul_comm]
    · have h1 : k.val ≠ l.val := fun e => h (Subtype.ext e)
      have h2 : ek.symm k ≠ ek.symm l := fun e => h (ek.symm.injective e)
      simp [literalBatchV,localLiteralBatchV,batchVelocityV,rawJac,literalIntegral,augmentedColumn,
        h1,h2,Ne.symm h1,Ne.symm h2]
  · let p := (batchEquiv owner slice s ek lab).symm t
    have hgt : g p=t.val := by
      change ((batchEquiv owner slice s ek lab)
        ((batchEquiv owner slice s ek lab).symm t)).val=t.val
      rw [Equiv.apply_symm_apply]
    change ((literalBatchV owner slice s (fun _=>d)).map (eval mz)) (i,j,k) (.inr ⟨t,f⟩) =
      literalIntegral g d z (.inr (p,f)) (ek.symm k) j i
    by_cases hj : j=f.val
    · subst j
      simp [literalBatchV,localLiteralBatchV,batchVelocityV,rawJac,literalIntegral,augmentedColumn,
        pureSecondMap,basisSecond,hgt,mz,m,same_x,active_placed_code,mul_comm]
    · simp [literalBatchV,localLiteralBatchV,batchVelocityV,rawJac,literalIntegral,augmentedColumn,
        pureSecondMap,basisSecond,hj,Ne.symm hj]

/-- The parent's per-batch geometry interface at zero fractional residue.
No minor selection is assumed: the selected augmented list has already
been proved independent and is reindexed literally into the raw matrix. -/
theorem supported_integral_batch130
    (ek : Fin e ≃ Slices slice s)
    (lab : Slices slice s × Fin q ≃ Labels owner s) (d : Fin b)
    (hq : q≤a) (hr : r≤(a-q)*b) :
    ∃ z : Raw r a b c, Function.Injective
      ((literalBatchV owner slice s (fun _=>d)).map (eval (Fourier129.supported owner slice z))).mulVec := by
  classical
  let g := selectOf owner slice s ek lab
  let ce := colsEquiv owner slice s ek lab d
  obtain ⟨z,_,hl⟩ := integral_coded_augmented_witness130 g d hq hr
  let M := (literalBatchV owner slice s (fun _=>d)).map
    (eval (Fourier129.supported owner slice (embedMarks slice s ek (integralMarks g z))))
  refine ⟨embedMarks slice s ek (integralMarks g z),?_⟩
  change Function.Injective M.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  let f := F ∘ ce.symm
  have h0 : ∑ p, f p • literalIntegral g d z p = 0 := by
    funext k j i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    let C := literalIntegral g d z
    change (∑ p, f p * C p k j i)=0
    calc
      _ = ∑ col : BatchColV owner slice s (fun _=>d), f (ce col)* C (ce col) k j i :=
        Fintype.sum_equiv ce.symm _ _ (fun _ => by rw [Equiv.apply_symm_apply])
      _ = ∑ col : BatchColV owner slice s (fun _=>d), M (i,j,ek k) col * F col := by
        refine Finset.sum_congr rfl fun col _ => ?_
        have hh := integral_adapter_entry owner slice s ek lab d z i j (ek k) col
        change M (i,j,ek k) col=C (ce col) (ek.symm (ek k)) j i at hh
        rw [ek.symm_apply_apply] at hh
        dsimp [f]
        rw [ce.symm_apply_apply,hh,mul_comm]
      _ = 0 := congrFun hF (i,j,ek k)
  have hz := Fintype.linearIndependent_iff.mp hl f h0
  funext col
  simpa only [f,Function.comp_apply,ce.symm_apply_apply,Pi.zero_apply] using hz (ce col)

#print axioms supported_integral_batch130
end
end RectangularH3.FortyEight.Mixed.Integral130
