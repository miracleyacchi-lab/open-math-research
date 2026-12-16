import Lean.Elab.Tactic.Omega

/-! Allocate all prescribed twin slopes at literal zero before moving
the two directional slope lists to a common injective point. -/
namespace RectangularH3.Four.PairedChart
variable {δ D k : Nat}

abbrev Row (p s : Nat) := Fin (p+2) ⊕ (Fin 2 × Fin s)

def nodal {p s : Nat} : Row p s → Nat :=
  Sum.elim (fun i => i.val) (fun x => x.1.val)

def zeroSeat (k : Nat) (h : δ ≤ D) (i : Fin δ) : Row (k+1-δ) (D-1) :=
  if hz : i.val=0 then .inl ⟨0,by omega⟩ else .inr (0,⟨i.val-1,by omega⟩)

theorem seats_distinct (h : δ ≤ D) : Function.Injective (zeroSeat k h) := by
  intro i j he
  unfold zeroSeat at he
  split at he <;> split at he
  · exact Fin.ext (by omega)
  · contradiction
  · contradiction
  · have hm := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj he)).2
    change i.val-1=j.val-1 at hm
    exact Fin.ext (by omega)

theorem all_zero (h : δ ≤ D) (i : Fin δ) : nodal (zeroSeat k h i)=0 := by
  unfold zeroSeat
  split <;> rfl

theorem seats_exact (h : δ = D) (i : Row (k+1-δ) (D-1)) (hi : nodal i=0)
    (hp : 0<D) : ∃ j : Fin δ, zeroSeat k (Nat.le_of_eq h) j=i := by
  cases i with
  | inl i =>
    refine ⟨⟨0,by omega⟩,?_⟩
    change i.val=0 at hi
    exact congrArg Sum.inl (Fin.ext hi.symm)
  | inr z =>
    obtain ⟨a,b⟩ := z
    change a.val=0 at hi
    refine ⟨⟨b.val+1,by omega⟩,?_⟩
    rw [zeroSeat,dif_neg (by dsimp;omega)]
    exact congrArg Sum.inr (Prod.ext (Fin.ext hi.symm) (Fin.ext rfl))

theorem sizes (h : δ≤D) (hp : 0<D) (hk : D+3≤k) :
    (k+1-δ)+1+(D-1)=k+D+1-δ ∧
    (k+1-δ)+2+2*(D-1)=k+2*D+1-δ ∧
    (k+1-δ)+δ=k+1 := by omega

#print axioms seats_distinct
#print axioms all_zero
#print axioms seats_exact
#print axioms sizes
end RectangularH3.Four.PairedChart
