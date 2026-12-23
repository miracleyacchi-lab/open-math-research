import X2LongAlignedFullLiteral1442
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule

/-- The original (69) literal donor columns, including every ordinary mark
and the d coefficient directions at every original mark. -/
noncomputable def longPrimaryColumns1520 {p e K l d : ℕ}
    (A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l))
    (W : Fin d→Fin p→ℂ) :
    (Fin p⊕Fin e)⊕(Fin d×(Fin p⊕Fin e))→(Fin K×Fin l→ℂ) :=
  Sum.elim (ordinary0134 A) (fun ah=>primaryDifference0134 A ah.2 (W ah.1))

/-- V24 §8.50 actually needs column independence, Pn≤Kl*, rather than
full span in the larger receiver. For aligned P=q*l, fill the exact
K0=q(d+1) rectangle by the accepted actual ordinary/difference span;
cardinality equals dimension. Extend second coordinates into K while
retaining the same literal slopes, velocities, third factors and W. -/
theorem x2_long_aligned_columns1520 {p e l q K d : ℕ}
    (hl : 0<l) (hq : 2≤q) (_he : e≤1)
    (hP : p+e=q*l) (hpK : K+3≤p)
    (hbudget : (p+e)*(d+1)≤K*l) :
    ∃ A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l),
      ∃ W : Fin d→Fin p→ℂ,
      Function.Injective A.slope ∧ (∀ h,A.slope h≠0) ∧
      LinearIndependent ℂ W ∧ (∀ a,∑ j,W a j=0) ∧
      LinearIndependent ℂ (longPrimaryColumns1520 A W) := by
  classical
  let K0 := q+d*q
  have hq0 : 0<q := by omega
  have hmul : K0*l≤K*l := by
    rw [hP] at hbudget
    have hh : K0*l=(q*l)*(d+1) := by dsimp [K0];ring
    rw [hh]
    exact hbudget
  have hK : K0≤K := Nat.le_of_mul_le_mul_right hmul hl
  have hp0 : q+d*q≤p := by dsimp [K0] at hK;omega
  obtain ⟨A0,W,hSl,hNZ,hW,hMass,hSpan⟩ :=
    x2_long_aligned_full_span1442 (m:=d) (w:=q) hl hq0 hq0 le_rfl hP hp0
  have hCard : Fintype.card ((Fin p⊕Fin e)⊕(Fin d×(Fin p⊕Fin e))) =
      finrank ℂ (Fin K0×Fin l→ℂ) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card]
    rw [hP]
    dsimp [K0]
    ring
  have hRange : Set.range (longPrimaryColumns1520 A0 W) =
      Set.range (ordinary0134 A0) ∪
      Set.range (fun ah : Fin d×(Fin p⊕Fin e)=>primaryDifference0134 A0 ah.2 (W ah.1)) := by
    ext v
    constructor
    · rintro ⟨h,rfl⟩
      cases h with
      | inl h => exact Or.inl ⟨h,rfl⟩
      | inr h => exact Or.inr ⟨h,rfl⟩
    · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
      · exact ⟨.inl h,rfl⟩
      · exact ⟨.inr h,rfl⟩
  have hLI0 : LinearIndependent ℂ (longPrimaryColumns1520 A0 W) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank _ hCard
    rw [hRange,span_union,hSpan]
  let A : LiteralDonor0134 ℂ (Fin p) (Fin e) (Fin K) (Fin l) :=
    ⟨A0.slope,A0.speed,fun h i=> if hi:i.val<K0 then A0.y h ⟨i.val,hi⟩ else 0,A0.z⟩
  let restrict : (Fin K×Fin l→ℂ)→ₗ[ℂ](Fin K0×Fin l→ℂ) :=
    { toFun := fun x ij=>x (Fin.castLE hK ij.1,ij.2)
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hy (h : Fin p⊕Fin e) (i : Fin K0) :
      A.y h (Fin.castLE hK i)=A0.y h i := by
    change (if hi:i.val<K0 then A0.y h ⟨i.val,hi⟩ else 0)=A0.y h i
    rw [dif_pos i.isLt]
  have hRead : restrict ∘ longPrimaryColumns1520 A W = longPrimaryColumns1520 A0 W := by
    funext a ij
    cases a with
    | inl h =>
      change ordinary0134 A h (Fin.castLE hK ij.1,ij.2)=ordinary0134 A0 h ij
      unfold ordinary0134
      rw [hy]
    | inr ah =>
      change primaryDifference0134 A ah.2 (W ah.1) (Fin.castLE hK ij.1,ij.2)=
        primaryDifference0134 A0 ah.2 (W ah.1) ij
      unfold primaryDifference0134
      simp only [hy]
      rfl
  refine ⟨A,W,hSl,hNZ,hW,hMass,?_⟩
  apply LinearIndependent.of_comp restrict
  rw [hRead]
  exact hLI0

#print axioms longPrimaryColumns1520
#print axioms x2_long_aligned_columns1520
end RectangularH3.X2
