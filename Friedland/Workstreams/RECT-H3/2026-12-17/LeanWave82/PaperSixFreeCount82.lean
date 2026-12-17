import PaperSixCellCosts76
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace RectangularH3.Paper

abbrev SixChartVar82 (b₀ E z g : ℕ) (F : SixCell76 b₀ → Type*) :=
  (Fin (E-z) × Fin z) ⊕ ((Fin 6 × (Fin (z-g) × Fin g)) ⊕ (Σ c, F c))

theorem pivot_complement_card82 {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J)
    [Fintype (Set.range e)] [Fintype {j : J // j ∉ Set.range e}] :
    Fintype.card {j : J // j ∉ Set.range e}=Fintype.card J-Fintype.card I := by
  rw [Fintype.card_subtype_compl,Fintype.card_range]

theorem six_chart_card82 (b₀ E z g : ℕ)
    (e : ∀ c : SixCell76 b₀, SixPort76 g c ↪ Fin E)
    (F : SixCell76 b₀ → Type*) [∀ c,Fintype (F c)]
    (hF : ∀ c, Fintype.card (F c)=E-Fintype.card (SixPort76 g c)) :
    Fintype.card (SixChartVar82 b₀ E z g F)+6*(b₀+10)*g =
      Fintype.card (SixCell76 b₀)*E+z*(E-z)+6*g*(z-g) := by
  classical
  have hs : (∑ c : SixCell76 b₀,Fintype.card (F c)) +
      (∑ c : SixCell76 b₀,Fintype.card (SixPort76 g c)) =
      Fintype.card (SixCell76 b₀)*E := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _c : SixCell76 b₀, E := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hF c]
        exact Nat.sub_add_cancel (by simpa using Fintype.card_le_of_embedding (e c))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have hp : (∑ c : SixCell76 b₀,Fintype.card (SixPort76 g c))=6*(b₀+10)*g := by
    have hc := Fintype.card_congr (incidentSwap76 (sixIncident76 (b₀:=b₀)))
    rw [Fintype.card_sigma,Fintype.card_sigma] at hc
    simp only [six_incidence_width76,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hc
    simp only [SixPort76,Fintype.card_prod,Fintype.card_fin,← Finset.sum_mul,hc]
  rw [hp] at hs
  simp only [SixChartVar82,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ = ((∑ c : SixCell76 b₀,Fintype.card (F c))+6*(b₀+10)*g)+z*(E-z)+6*g*(z-g) := by ring
    _ = _ := by
      rw [hs]
      simp [SixCell76]

theorem six_chart_physical82 (b₀ E z g : ℕ)
    (e : ∀ c : SixCell76 b₀, SixPort76 g c ↪ Fin E)
    [∀ c, Fintype (Set.range (e c))]
    [∀ c, Fintype {j : Fin E // j ∉ Set.range (e c)}] :
    Fintype.card (SixChartVar82 b₀ E z g (fun c => {j : Fin E // j ∉ Set.range (e c)}))+
      6*(b₀+10)*g = Fintype.card (SixCell76 b₀)*E+z*(E-z)+6*g*(z-g) :=
  six_chart_card82 b₀ E z g e _ fun c => by
    rw [pivot_complement_card82 (e c),Fintype.card_fin]

#print axioms six_chart_physical82
end RectangularH3.Paper
