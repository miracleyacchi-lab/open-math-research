import CoreFanLocalGeometry245
import CoreFanVertexReceipt249

/-! The reserve construction needs the first h marked row planes
jointly to span the physical quotient, not only injectivity of each
plane. The actual block-sum shape preserves this extra condition. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p h : ℕ}

def fanLocalPrefix255 (D : Blocks149 n q R p) (g : S) (incl : Fin h ↪ Fin p) :
    Matrix (Fin (q g)) (Fin h × Fin (n g)) ℂ :=
  fun d ij => D.F g (incl ij.1) ij.2 d

def fanGlobalPrefix255 (D : Blocks149 n q R p) (incl : Fin h ↪ Fin p) :
    Matrix (Out149 q) (Fin h × Col149 n) ℂ :=
  fun d ij => D.globalF (incl ij.1) ij.2 d

theorem fan_prefix_dispatch255 (D : Blocks149 n q R p) (incl : Fin h ↪ Fin p)
    (hSpan : ∀ g, Function.Surjective (fanLocalPrefix255 D g incl).mulVec) :
    Function.Surjective (fanGlobalPrefix255 D incl).mulVec := by
  classical
  intro y
  choose v hv using fun g => hSpan g (fun d => y ⟨g,d⟩)
  refine ⟨fun ij => v ij.2.1 (ij.1,ij.2.2),?_⟩
  funext d
  obtain ⟨g,d⟩ := d
  change (∑ ij : Fin h × Col149 n, D.globalF (incl ij.1) ij.2 ⟨g,d⟩ *
      v ij.2.1 (ij.1,ij.2.2)) = y ⟨g,d⟩
  rw [Fintype.sum_prod_type]
  have hsum (i : Fin h) :
      ∑ j : Col149 n, D.globalF (incl i) j ⟨g,d⟩ * v j.1 (i,j.2) =
        ∑ j : Fin (n g), D.F g (incl i) j d * v g (i,j) := by
    rw [Fintype.sum_sigma,Finset.sum_eq_single g]
    · simp
    · intro a _ hne
      simp [Blocks149.globalF,Ne.symm hne]
    · simp
  simp_rw [hsum]
  have he := congrFun (hv g) d
  simpa only [Matrix.mulVec,dotProduct,fanLocalPrefix255,Fintype.sum_prod_type] using he

#print axioms fan_prefix_dispatch255
end
end RectangularH3.FortyEight.SmallWide
