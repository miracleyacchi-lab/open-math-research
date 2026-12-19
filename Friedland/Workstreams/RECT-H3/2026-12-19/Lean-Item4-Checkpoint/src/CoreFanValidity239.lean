import CoreFanRosterGlue234
import CoreFanAffineMinor199

/-! In addition to pair ranks, the physical target chart needs exact
product rank and injectivity of each selected row plane. A single
actual marked witness supplies these guards in the canonical frame. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
noncomputable section

theorem fan_valid_from_seed239 {p k n H : ℕ} (hH : H ≤ p*n)
    (z₀ : CoreMarkIndex226 (p*n-H) p n → ℂ)
    (hPivot : (pivotLeft (coreMarkRows226.map (eval z₀)) (fanCanonicalPivot234 p n H hH)).det ≠ 0)
    (hRows : ∀ i : Fin p, i.val<k → Function.Injective
      (Matrix.of (fun (d : Fin H) (j : Fin n) =>
        (coreMarkFrame226 (fanCanonicalPivot234 p n H hH)).map (eval z₀) (i,j) d)).mulVec) :
    Contact.Generic (fanValid234 p k n H hH) := by
  classical
  let e := fanCanonicalPivot234 p n H hH
  let A : Matrix (Fin (p*n-H)) (Fin p × Fin n) (MarkPoly226 (p*n-H) p n) :=
    coreMarkRows226
  let F := coreMarkFrame226 e
  let selected : Fin (p*n-H) ↪ Fin p × Fin n :=
    ⟨fun i => e.symm (.inl i),fun _ _ hi => Sum.inl.inj (e.symm.injective hi)⟩
  have hM : Contact.Generic (fun z => Function.Surjective (A.map (eval z)).mulVec) :=
    Contact.generic_surjective A ⟨z₀, core_minor_full_onto199 _ selected hPivot⟩
  have hF := core_canonical_frame_open222 A e z₀ hPivot
  let C (i : Selected151 p k) : Matrix (Fin H) (Fin n) (MarkPoly226 (p*n-H) p n) :=
    Matrix.of (fun d j => F (i.val,j) d)
  have hg (i : Selected151 p k) := Contact.generic_injective (C i)
    ⟨z₀,hRows i.val i.property⟩
  have hC := Contact.generic_forall hg
  exact ((hM.and hF).and hC).mono (fun z ⟨⟨h1,h2,h3⟩,h4⟩ =>
    ⟨h1,h2,h3,fun i hi => h4 ⟨i,hi⟩⟩)

#print axioms fan_valid_from_seed239
end
end RectangularH3.FortyEight.SmallWide
