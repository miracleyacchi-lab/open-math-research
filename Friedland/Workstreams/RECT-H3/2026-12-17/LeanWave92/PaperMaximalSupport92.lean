import PaperGaleMaxRank84
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Choose the maximal word rank on the actual maximal operator stratum,
not over coefficient matrices on which the kernel dimension can jump. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K E I H : Type} [Field K] [Fintype E] [Fintype I] [Fintype H]

def wordMatrix92 (L : I → Submodule K (E → K)) (w : ∀ i, L i) : Matrix E I K :=
  fun e i => (w i : E → K) e

def operatorMax92 (L : I → Submodule K (E → K)) (G : Matrix H I K) : Prop :=
  ∀ D : Matrix H I K, finrank K (LinearMap.range (galeLabels83 D L)) ≤
    finrank K (LinearMap.range (galeLabels83 G L))

omit [Fintype E] [Fintype H] in
theorem choose_actual_max_support92 (L : I → Submodule K (E → K))
    (allowed : Matrix H I K → Prop)
    (hne : ∃ G, operatorMax92 L G ∧ allowed G) :
    ∃ (G : Matrix H I K) (f : ∀ i, L i),
      operatorMax92 L G ∧ allowed G ∧ galeLabels83 G L f = 0 ∧
      ∀ (D : Matrix H I K) (w : ∀ i, L i),
        operatorMax92 L D → allowed D → galeLabels83 D L w=0 →
        (wordMatrix92 L w).rank ≤ (wordMatrix92 L f).rank := by
  classical
  let good := fun n : Nat => ∃ (G : Matrix H I K) (f : ∀ i, L i),
    operatorMax92 L G ∧ allowed G ∧ galeLabels83 G L f=0 ∧ (wordMatrix92 L f).rank=n
  obtain ⟨Q,hQ,hQa⟩ := hne
  have h0 : good ((wordMatrix92 L (0 : ∀ i, L i)).rank) :=
    ⟨Q,0,hQ,hQa,map_zero _,rfl⟩
  obtain ⟨G,f,hG,hGa,hf,he⟩ := Nat.findGreatest_spec
    (P:=good) (Matrix.rank_le_card_width (wordMatrix92 L (0 : ∀ i, L i))) h0
  refine ⟨G,f,hG,hGa,hf,fun D w hD hDa hw => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (Matrix.rank_le_card_width _) ⟨D,w,hD,hDa,hw,rfl⟩

theorem choose_maximal_gale_word92 (L : I → Submodule K (E → K)) :
    ∃ (G : Matrix H I K) (f : ∀ i, L i),
      operatorMax92 L G ∧ galeLabels83 G L f = 0 ∧
      ∀ (D : Matrix H I K) (w : ∀ i, L i),
        operatorMax92 L D → galeLabels83 D L w=0 →
        (wordMatrix92 L w).rank ≤ (wordMatrix92 L f).rank := by
  have hne : ∃ G : Matrix H I K, operatorMax92 L G ∧ True := by
    obtain ⟨G,hG⟩ := exists_fixed_gale_max84 (H:=H) L
    exact ⟨G,hG,trivial⟩
  obtain ⟨G,f,hG,_,hf,hm⟩ := choose_actual_max_support92 L (fun _ : Matrix H I K => True) hne
  exact ⟨G,f,hG,hf,fun D w hD hw => hm D w hD trivial hw⟩

#print axioms choose_actual_max_support92
#print axioms choose_maximal_gale_word92
end RectangularH3.Paper
