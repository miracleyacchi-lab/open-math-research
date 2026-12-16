import HeteroReindex26
import PencilEvenSlice
import PencilWideBudget

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

/-- One open two-plane specialization, with either parity of owner count.
It works at any prescribed embedding of its owners into the global labels. -/
theorem pair_local {a b t r : ℕ} (ht : 3≤t) (ha : t≤a) (hab : a≤b)
    (hcost : 2*(a*b)≤2*r+t*L a b) :
    ∃ (P : Type) (fp : Fintype P), letI := fp; ∃ (z : P → Bool → ℂ),
        Fintype.card P=t ∧
        ∀ q : P ↪ Fin r, ∃ p : Var (Fin a) (Fin b) r → ℂ,
          Function.Surjective ((matrix q z).map (eval p)).mulVec := by
  classical
  by_cases ho : t%2=1
  · let v := t/2
    let d := a-t
    let m := (b-a)/2
    let k := (b-a)%2
    have he : 2*v+1=t := by dsimp [v]; omega
    have hA : 2*v+1+d=a := by dsimp [d]; omega
    have hB : 2*v+1+d+(2*m+k)=b := by dsimp [m,k]; omega
    have hv : 0<v := by dsimp [v]; omega
    have hk : k≤1 := by dsimp [k]; omega
    have cost : 2*(Wide.need v d m k + t)+t*L a b = 2*(a*b)+k := by
      have hL : L a b=2*v+d+(2*v+d)+(2*m+k) := by unfold L; omega
      rw [hL,← he,← hA,← hB]
      unfold Wide.need
      ring
    have hneed : Wide.need v d m k≤r-t := by omega
    let A : Axis v d ≃ Fin a := Fintype.equivFinOfCardEq (by simpa [Axis,Head] using hA)
    let B : Wide.ColAxis v d m k ≃ Fin b := Fintype.equivFinOfCardEq
      (by simpa [Wide.ColAxis,Axis,Head,Wide.Extra,Nat.mul_comm m] using hB)
    have hP : Fintype.card (Head v)=t := by simpa [Head] using he
    refine ⟨Head v,inferInstance,pencil,hP,fun q => reindex_local A B q pencil ?_⟩
    have hcard : Fintype.card (Wide.More v d m k) ≤ r-Fintype.card (Head v) := by
      rw [hP]
      apply le_trans _ hneed
      exact le_of_eq (by simp [Wide.More,Ext,Wide.Extra,Wide.need]; ring)
    exact slice q pencil (fun i => .inl i) (fun i => .inl (.inl i))
      Wide.xx Wide.yy hcard (Wide.all_wide_cells hv)
  · let u := t/2
    let x := a-2*u
    let y := b-2*u
    have ht' : 2*u=t := by dsimp [u]; omega
    have hA : a=x+2*u := by dsimp [x]; omega
    have hB : b=y+2*u := by dsimp [y]; omega
    have hL : L a b+2=a+b := by unfold L; omega
    have cost : 2*(x*y+u*y+x*u+2*u)+(2*u)*L a b = 2*(a*b) := by
      calc
        _ = 2*(x*y+u*y+x*u)+(2*u)*(L a b+2) := by ring
        _ = _ := by rw [hL,hA,hB]; ring
    have hneed : x*y+u*y+x*u≤r-2*u := by rw [← ht'] at hcost; omega
    obtain ⟨f⟩ := evenMark_nonempty u
    refine ⟨EvenHeads u,inferInstance,evenMark f,
      by simpa [EvenHeads,Nat.mul_comm u] using ht',?_⟩
    exact even_slice (by simpa [ht'] using ha) (by simpa [ht'] using ha.trans hab)
      (by simpa only [Fintype.card_fin] using hneed) f

#print axioms pair_local
end
end RectangularH3.ShortPencil.Hetero
