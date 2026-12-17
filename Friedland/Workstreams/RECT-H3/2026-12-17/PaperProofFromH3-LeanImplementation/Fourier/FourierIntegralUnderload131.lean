import FourierPhysicalRoster131
import FourierIntegralAdapter130

/-! A zero-residue batch with fewer active arms than its full
capacity. Keep every physical radial and restrict only the arm list. -/
namespace RectangularH3.FortyEight.Mixed.Integral130
open Matrix MvPolynomial RectangularH3.FortyEight.Mixed.Fourier129 RectangularH3.Fourier130
noncomputable section
variable {r a b c e q : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι) (s : ι)

theorem integral_underload_witness131 (ek : Fin e ≃ Slices slice s)
    (use : Labels owner s ↪ Fin e × Fin q) (d : Fin b) (hfit : e*q ≤ r)
    (hq : q ≤ a) (hr : r ≤ (a-q)*b) :
    ∃ z : Raw r a b c, Function.Injective
      ((literalBatchV owner slice s (fun _ => d)).map
        (eval (supported owner slice z))).mulVec := by
  classical
  let active : Labels owner s ↪ Fin r := Function.Embedding.subtype _
  obtain ⟨sel,hsel⟩ := retain_embedding_of_owner active use (by simpa using hfit)
  have hn (t : Labels owner s) : sel (use t) = t.val := hsel t
  obtain ⟨m,_,hi⟩ := integral_coded_augmented_witness130 (a:=a) sel d hq hr
  let x : Fin r → Fin a → ℂ := xAt m
  let y : Fin r → Fin b → ℂ := yAt m
  let u : Labels owner s → Fin e → ℂ := fun t k =>
    if (use t).1 = k then 1 else 0
  let z := rawPlacement ek x y u
  refine ⟨z, Matrix.mulVec_injective_iff.mpr ?_⟩
  apply LinearIndependent.of_comp (pullRows ek)
  rw [show z = rawPlacement ek x y u from rfl, literal_readout]
  apply LinearIndependent.comp _ _ (Equiv.injective _)
  let off : {p : Labels owner s × Fin b // p.2 ≠ d} ↪ (Fin e × Fin q) × Free d :=
    ⟨fun p => (use p.val.1,⟨p.val.2,p.property⟩), by
      intro i j h
      apply Subtype.ext
      apply Prod.ext
      · exact use.injective (congrArg Prod.fst h)
      · exact congrArg (fun z : (Fin e × Fin q) × Free d => z.2.val) h⟩
  have he : (Sum.elim (literalCarry x y)
      (fun p : {p : Labels owner s × Fin b // p.2 ≠ d} =>
        literalArm (fun t => x t.val) u p.val)) =
      literalIntegral sel d m ∘ ((Function.Embedding.refl (Fin e × Fin r)).sumMap off) := by
    funext col k
    rcases col with ⟨l,t⟩ | ⟨⟨t,j⟩,hj⟩
    · change (if l=k then radial (x t) (y t) else 0) =
        augmentedColumn (integralMarks sel m) (fun _ => d) (.inl (l,t)) k
      by_cases h : l=k
      · subst l
        simp only [x,y,augmentedColumn,Pi.single_eq_same]
        rfl
      · simp [h,Ne.symm h,augmentedColumn]
    · change u t k • radial (x t.val) (basisSecond j) =
        augmentedColumn (integralMarks sel m) (fun _ => d)
          (.inr ⟨sel (use t),⟨j,hj⟩⟩) k
      have hcode : integralMarks sel m (.inr (sel (use t),k)) = u t k := by
        rcases htk : use t with ⟨l,g⟩
        rw [code_at]
        simp [u,htk]
      change _ = integralMarks sel m (.inr (sel (use t),k)) •
        pureSecondMap (integralMarks sel m) (sel (use t)) (basisSecond j)
      rw [hcode,hn]
      rfl
  rw [he]
  exact hi.comp _ (Function.Embedding.injective _)

#print axioms integral_underload_witness131
end
end RectangularH3.FortyEight.Mixed.Integral130
