import SixOneActualAllLabelPivot
import SixOneActualPivotLineOutput
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function Module MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_physical_pivot_lift {k s : ℕ} (hk : 9 ≤ k)
    (x : Fin 6 × Fin (3*k+s) × Fin (3*k+s) → ℂ)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection x v (actualD1OwnerRow hk v))))
    (hY : ∀ v j, (Y v j).val = ((rawOwnerFrame v).map (eval x)).col
      (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s)))
    (d : ActualD1Label k s) (hPivot : Surjective (actualD1PhysicalPivot hk d x).mulVec) :
    let Q := fun v => rawOwnerProjection x v (actualD1OwnerRow hk v)
    let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
    let S (w : ActualD1Neighbor k s d → ℂ) (g : Fin 6) (r : Fin (d1ActualK k s g)) :=
      ∑ j, Q g (y (actualD1Neighbor k s d j)) r*w j
    (∀ (a : Fin (d1ActualK k s (d.1+1)) → ℂ) (b : Fin (d1ActualK k s (d.1+2)) → ℂ),
      ∃ (w : ActualD1Neighbor k s d → ℂ) (α β : ℂ),
      (∀ r, α * Q (d.1+1) (y d) r + S w (d.1+1) r = a r) ∧
      (∀ r, β * Q (d.1+2) (y d) r + S w (d.1+2) r = b r)) ∧
    ∀ (w : ActualD1Neighbor k s d → ℂ), (actualD1PhysicalPivot hk d x).mulVec w=0 →
      (∃ α : ℂ, ∀ r, S w (d.1+1) r = α * Q (d.1+1) (y d) r) ∧
      (∃ β : ℂ, ∀ r, S w (d.1+2) r = β * Q (d.1+2) (y d) r) := by
  classical
  dsimp only
  let g₁ := d.1+1
  let g₂ := d.1+2
  let e₁ := actualD1FullRowIndex (s:=s) hk g₁
  let e₂ := actualD1FullRowIndex (s:=s) hk g₂
  let Q := fun v => rawOwnerProjection x v (actualD1OwnerRow hk v)
  let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
  let U (l : ActualD1Label k s) (r : Fin ((d1ActualK k s g₁-1)+1)) := Q g₁ (y l) (e₁ r)
  let V (l : ActualD1Label k s) (r : Fin ((d1ActualK k s g₂-1)+1)) := Q g₂ (y l) (e₂ r)
  have hread (g : Fin 6) (l : ActualD1Label k s) (r : Fin (d1ActualK k s g)) :
      ((((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame l.1).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
        (actualD1OwnerRow hk g r) (actualD1OwnerMarkPos hk l) = Q g (y l) r := by
    rcases l with ⟨v,j⟩
    change Q g (((rawOwnerFrame v).map (eval x)).col (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s))) r = _
    rw [← hY]
    rfl
  let P : Matrix (ActualD1PivotRows k s d.1) (ActualD1Neighbor k s d) ℂ :=
    Matrix.of fun r j => r.elim (linePivot (U d) (U (actualD1Neighbor k s d j)))
      (linePivot (V d) (V (actualD1Neighbor k s d j)))
  have he : actualD1PhysicalPivot hk d x = P := by
    ext r j
    rcases r with r|r
    · have h (l : ActualD1Label k s) (q : Fin ((d1ActualK k s g₁-1)+1)) :
          ((((rawOwnerFrame g₁).map (eval x))⁻¹ * (rawOwnerFrame l.1).map (eval x)) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
            (actualD1OwnerRow hk g₁ (e₁ q)) (actualD1OwnerMarkPos hk l) = U l q := hread g₁ l (e₁ q)
      simp only [actualD1PhysicalPivot,actualFullPivotFromFrames,P,Matrix.of_apply,Sum.elim_inl,
        linePivot,comp_apply,← show actualD1FullRowIndex (s:=s) hk (d.1+1)=e₁ from rfl]
      exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (h d 0) (h _ r.succ))
        (congrArg₂ (· * ·) (h d r.succ) (h _ 0))
    · have h (l : ActualD1Label k s) (q : Fin ((d1ActualK k s g₂-1)+1)) :
          ((((rawOwnerFrame g₂).map (eval x))⁻¹ * (rawOwnerFrame l.1).map (eval x)) :
            Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ)
            (actualD1OwnerRow hk g₂ (e₂ q)) (actualD1OwnerMarkPos hk l) = V l q := hread g₂ l (e₂ q)
      simp only [actualD1PhysicalPivot,actualFullPivotFromFrames,P,Matrix.of_apply,Sum.elim_inr,
        linePivot,comp_apply,← show actualD1FullRowIndex (s:=s) hk (d.1+2)=e₂ from rfl]
      exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (h d 0) (h _ r.succ))
        (congrArg₂ (· * ·) (h d r.succ) (h _ 0))
  have hh (g : Fin 6) : 2 ≤ d1ActualK k s g - 1 := by
    unfold d1ActualK d1EvenK
    split_ifs <;> omega
  have hp : Surjective P.mulVec := he ▸ hPivot
  obtain ⟨hO,hK⟩ := actualLineRows_output (hh g₁) (hh g₂) (U d) (V d)
    (fun j => U (actualD1Neighbor k s d j)) (fun j => V (actualD1Neighbor k s d j)) hp
  constructor
  · intro a b
    obtain ⟨w,α,β,ha,hb⟩ := hO (a ∘ e₁) (b ∘ e₂)
    refine ⟨w,α,β,?_,?_⟩
    · intro r
      obtain ⟨t,rfl⟩ := e₁.surjective r
      exact ha t
    · intro r
      obtain ⟨t,rfl⟩ := e₂.surjective r
      exact hb t
  · intro w hw
    have hw' : P.mulVec w=0 := he ▸ hw
    obtain ⟨⟨α,ha⟩,⟨β,hb⟩⟩ := hK w hw'
    refine ⟨⟨α,?_⟩,⟨β,?_⟩⟩
    · intro r
      obtain ⟨t,rfl⟩ := e₁.surjective r
      exact ha t
    · intro r
      obtain ⟨t,rfl⟩ := e₂.surjective r
      exact hb t
end
end RectangularH3.FirstAxes.SixOne
