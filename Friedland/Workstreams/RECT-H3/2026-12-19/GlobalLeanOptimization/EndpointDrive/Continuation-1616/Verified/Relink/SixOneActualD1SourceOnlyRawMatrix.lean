import SixOneActualOwnerIndex
import SixOneSourceOnlyRawMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
noncomputable section

abbrev ActualD1PivotRows (k s : ℕ) (i : Fin 6) :=
    Fin (d1ActualK k s (i+1)-1) ⊕ Fin (d1ActualK k s (i+2)-1)

abbrev ActualD1PivotN (k s : ℕ) (i : Fin 6) :=
  (d1ActualK k s (i+1)-1) + (d1ActualK k s (i+2)-1)

def actualD1PivotRowEquiv (k s : ℕ) (i : Fin 6) :
    Fin (ActualD1PivotN k s i) ≃ ActualD1PivotRows k s i := finSumFinEquiv.symm

def actualD1EvenNeighborIndex {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3) :
    Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) ≃ Fin (d1ActualM k s (actualD1EvenOwner i)-1) :=
  finCongr (by
    have h := d1ActualFullDimensions hk hs (actualD1EvenOwner i)
    have hi : (actualD1EvenOwner i).val % 2 = 0 := by fin_cases i <;> decide
    simp only [hi,if_true] at h
    unfold ActualD1PivotN
    omega)

def actualD1FullRowIndex {k s : ℕ} (hk : 9 ≤ k) (i : Fin 6) :
    Fin ((d1ActualK k s i-1)+1) ≃ Fin (d1ActualK k s i) :=
  finCongr (by
    have h : 0 < d1ActualK k s i := by
      unfold d1ActualK d1EvenK
      split_ifs <;> omega
    omega)

def actualD1LiteralRawWeight {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3)
    (l : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) →
      MvPolynomial (Fin 6 × Fin (3*k+s) × Fin (3*k+s)) ℂ :=
  let u := actualD1EvenOwner i
  let d : ActualD1Label k s := ⟨u,l⟩
  rawEvenWeight u (u+1) (u+2)
    (actualD1OwnerRow hk (u+1) ∘ actualD1FullRowIndex hk (u+1))
    (actualD1OwnerRow hk (u+2) ∘ actualD1FullRowIndex hk (u+2))
    (actualD1OwnerMarkPos hk d)
    (fun j => actualD1OwnerMarkPos hk
      (actualD1Neighbor k s d (actualD1EvenNeighborIndex hk hs i j)))
    (actualD1PivotRowEquiv k s u)

def actualD1SourceOnlyRawMatrix {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (i : Fin 3) (g : Fin 6) {P T : Type*}
    (owner : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ) :
    Matrix (Fin (d1ActualK k s g) × T)
      (Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕ P)
      (MvPolynomial (SourceOnlyVar (Fin 6) (Fin (3*k+s))
        (Fin (d1ActualM k s (actualD1EvenOwner i))) T) ℂ) :=
  let u := actualD1EvenOwner i
  sourceOnlyMinorMatrix u g (actualD1OwnerRow hk g)
    (fun j => actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)) owner
    (fun d j => actualD1OmitEquiv k s (⟨u,owner d⟩ : ActualD1Label k s)
      (some (actualD1EvenNeighborIndex hk hs i j))) rate
    (fun d => actualD1LiteralRawWeight hk hs i (owner d))

end
end RectangularH3.FirstAxes.SixOne
