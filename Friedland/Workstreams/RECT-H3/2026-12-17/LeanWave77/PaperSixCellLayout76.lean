import PaperCellPortCount76
import Mathlib.Data.Fintype.Sum
open scoped BigOperators
namespace RectangularH3.Paper

abbrev OffDiagonal76 := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}
abbrev SixCell76 (b₀ : ℕ) := (Fin 6 × Fin b₀) ⊕ OffDiagonal76

def sixIncident76 {b₀ : ℕ} (i : Fin 6) (q : SixCell76 b₀) : Prop :=
  match q with
  | Sum.inl p => p.1 = i
  | Sum.inr p => p.val.1=i ∨ p.val.2=i

instance sixIncident_decidable76 (b₀ : ℕ) : DecidableRel (sixIncident76 (b₀:=b₀)) :=
  fun i q => match q with
  | Sum.inl p => inferInstanceAs (Decidable (p.1=i))
  | Sum.inr p => inferInstanceAs (Decidable (p.val.1=i ∨ p.val.2=i))

private theorem inc_scalar_count76 :
    ∀ i : Fin 6, Fintype.card {p : OffDiagonal76 // p.val.1=i ∨ p.val.2=i} = 10 := by
  decide +kernel

def sixIncidentEquiv76 (b₀ : ℕ) (i : Fin 6) :
    {q : SixCell76 b₀ // sixIncident76 i q} ≃
      Fin b₀ ⊕ {p : OffDiagonal76 // p.val.1=i ∨ p.val.2=i} where
  toFun x := match x with
  | ⟨Sum.inl p,_⟩ => Sum.inl p.2
  | ⟨Sum.inr p,h⟩ => Sum.inr ⟨p,h⟩
  invFun x := match x with
  | Sum.inl j => ⟨Sum.inl (i,j),rfl⟩
  | Sum.inr p => ⟨Sum.inr p.val,p.property⟩
  left_inv := by
    rintro ⟨p,h⟩
    rcases p with p|p
    · rcases p with ⟨j,k⟩
      have he : j=i := h
      subst j
      rfl
    · rfl
  right_inv := by
    rintro (p|p)
    · rfl
    · rfl

theorem six_incidence_width76 (b₀ : ℕ) (i : Fin 6) :
    Fintype.card {q : SixCell76 b₀ // sixIncident76 i q} = b₀+10 := by
  rw [Fintype.card_congr (sixIncidentEquiv76 b₀ i),Fintype.card_sum,Fintype.card_fin,inc_scalar_count76]

#print axioms six_incidence_width76
end RectangularH3.Paper
