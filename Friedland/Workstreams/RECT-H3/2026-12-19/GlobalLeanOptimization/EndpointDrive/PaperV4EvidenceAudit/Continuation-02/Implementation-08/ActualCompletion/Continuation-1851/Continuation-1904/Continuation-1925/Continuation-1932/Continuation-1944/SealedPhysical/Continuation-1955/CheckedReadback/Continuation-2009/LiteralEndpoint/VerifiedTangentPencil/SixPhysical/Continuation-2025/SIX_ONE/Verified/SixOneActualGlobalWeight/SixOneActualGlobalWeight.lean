import SixOneActualPivotWeights
import SixOneActualStitchedPacket
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
noncomputable section

def actualD1GuardWeight {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (d : ActualD1Label k s)
    (j : ActualD1Neighbor k s d) : ℂ := by
  classical
  exact if h : ∃ i, actualD1EvenOwner i=d.1 then
    let i := Classical.choose h
    let h₀ := (Classical.choose_spec h).symm
    let l := finCongr (congrArg (d1ActualM k s) h₀) d.2
    let v := finCongr (congrArg (fun u => d1ActualM k s u-1) h₀) j
    MvPolynomial.eval x (actualD1LiteralRawWeight hk hs i l ((actualD1EvenNeighborIndex hk hs i).symm v))
  else 0

theorem actualD1GuardWeight_even {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (i : Fin 3) (l : Fin (d1ActualM k s (actualD1EvenOwner i)))
    (j : ActualD1Neighbor k s (⟨actualD1EvenOwner i,l⟩ : ActualD1Label k s)) :
    actualD1GuardWeight hk hs x ⟨actualD1EvenOwner i,l⟩ j =
      MvPolynomial.eval x (actualD1LiteralRawWeight hk hs i l ((actualD1EvenNeighborIndex hk hs i).symm j)) := by
  classical
  let h : ∃ v, actualD1EvenOwner v=actualD1EvenOwner i := ⟨i,rfl⟩
  unfold actualD1GuardWeight
  rw [dif_pos h]
  have hT (v : Fin 3) (hv : actualD1EvenOwner v=actualD1EvenOwner i) :
      MvPolynomial.eval x (actualD1LiteralRawWeight hk hs v (finCongr (congrArg (d1ActualM k s) hv.symm) l)
        ((actualD1EvenNeighborIndex hk hs v).symm
          (finCongr (congrArg (fun u => d1ActualM k s u-1) hv.symm) j))) =
      MvPolynomial.eval x (actualD1LiteralRawWeight hk hs i l ((actualD1EvenNeighborIndex hk hs i).symm j)) := by
    obtain rfl := actualEvenOwner_injective_stitch hv
    rfl
  exact hT (Classical.choose h) (Classical.choose_spec h)

theorem actualD1GuardWeight_ker {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (x : D1OwnerRaw k s → ℂ) (hx : MvPolynomial.eval x (actualD1AllPivotGuard hk hs) ≠ 0)
    (d : ActualD1Label k s) :
    (actualD1PhysicalPivot hk d x).mulVec (actualD1GuardWeight hk hs x d)=0 := by
  classical
  rcases d with ⟨u,l⟩
  by_cases h : ∃ i, actualD1EvenOwner i=u
  · obtain ⟨i,rfl⟩ := h
    let d : ActualD1Label k s := ⟨actualD1EvenOwner i,l⟩
    let e := actualD1EvenNeighborIndex hk hs i
    let er := actualD1PivotRowEquiv k s d.1
    let M := actualD1PhysicalPivot hk d x
    let w := MvPolynomial.eval x ∘ actualD1LiteralRawWeight hk hs i l
    have hc : actualD1GuardWeight hk hs x d = w ∘ e.symm :=
      funext fun j => actualD1GuardWeight_even hk hs x i l j
    have H : (M.submatrix er e).mulVec w=0 :=
      (actualD1EvenWeight_on_full_pivot hk hs x i l hx).2.1
    rw [Matrix.submatrix_mulVec_equiv] at H
    change M.mulVec (actualD1GuardWeight hk hs x d)=0
    rw [hc]
    funext r
    obtain ⟨q,rfl⟩ := er.surjective r
    exact congrFun H q
  · have h0 : (actualD1GuardWeight hk hs x ⟨u,l⟩ : ActualD1Neighbor k s ⟨u,l⟩ → ℂ) = 0 := by
      funext j
      unfold actualD1GuardWeight
      rw [dif_neg h]
      rfl
    rw [h0,Matrix.mulVec_zero]
end
end RectangularH3.FirstAxes.SixOne
