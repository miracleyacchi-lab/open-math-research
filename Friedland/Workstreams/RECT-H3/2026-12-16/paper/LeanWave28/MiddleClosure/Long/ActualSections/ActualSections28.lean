import SelectedRadials28
import RelationExit28

/-! Direct exit for the original marked polynomial section family.
    No incidence, moving map, relation columns, row-wise transport,
    outside evaluation or unspecified auxiliary parent plane is input. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H ρ w n q₀ a₀ N : ℕ} {I : Type*} {scale Kmax : ℝ}

/-- Residual geometric data for a polynomial section over the actual
    first and second marks. The equal-projection-rank hypothesis only
    compares the full, intrinsic relation spaces, not a chosen basis. -/
def SectionRanks28 (H ρ w : ℕ) (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (z : Marks25 r a b → ℂ) : Prop :=
  let Q := selectedRadials28 out z
  let S := LinearMap.ker (sectionMap28 z F)
  let Y := fun l => sectionValue28 z (liftSection28 (t l) (u l) (v l))
  let U := fullRelations28 Q Y (fun i => Radial25 z (out i))
  finrank ℂ S = r+H ∧
  LinearIndependent ℂ (fun l => Q.mkQ (Y l)) ∧
  (∀ l, finrank ℂ ((LinearMap.range (pairMap28 z (t l))).map S.mkQ) ≤ w) ∧
  ∀ i j : Fin ρ ↪ Fin N, finrank ℂ (U.map (restrict28 i)) = finrank ℂ (U.map (restrict28 j))

theorem intrinsic_sections28 (hr : r ≤ a*b) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r) (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hR : ∀ i, sectionEq28 F (radialSection28 a b i))
    (hX : ∀ l, sectionEq28 F (liftSection28 (t l) (u l) (v l)))
    (hg : Contact.Generic (SectionRanks28 H ρ w out t u v F)) :
    Contact.Generic (IntrinsicProfile28 (a := a) (b := b) H ρ w out) := by
  apply (hg.and (radial_independent28 hr)).mono
  rintro z ⟨⟨hd,hi,hw,hu⟩,hli⟩
  have hrz (i : Fin r) : Radial25 z i ∈ LinearMap.ker (sectionMap28 z F) := by
    rw [← radial_value28]
    exact section_mem28 z F _ (hR i)
  refine ⟨hρ,LinearMap.ker (sectionMap28 z F),selectedRadials28 out z,
    fun l => LinearMap.range (pairMap28 z (t l)),
    fun l => sectionValue28 z (liftSection28 (t l) (u l) (v l)),
    hd,?_,selected_rank28 z hli out,hrz,fun l => section_mem28 z F _ (hX l),hi,
    moving_jets28 out t ht u v F hR hX z,hw,hu⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact hrz i

theorem no_sections28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (hR : ∀ i, sectionEq28 F (radialSection28 a b i))
    (hX : ∀ l, sectionEq28 F (liftSection28 (t l) (u l) (v l)))
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (SectionRanks28 H ρ w out t u v F) := by
  intro h
  apply no_intrinsic28 hs (fun _ : Unit => H) (fun _ => N) (fun _ => ρ) (fun _ => w)
    (fun _ => out) (fun _ _ _ => ⟨n,q₀,a₀,scale,Kmax,hq,ha,hscale,hk,hB,hkq,htest⟩)
  exact (intrinsic_sections28 (expected_pos_lt_product hs).2.le hρ out t ht u v F hR hX h).mono
    (fun _ hx => ⟨(),hx⟩)

#print axioms intrinsic_sections28
#print axioms no_sections28
end
end RectangularH3.FortyEight
