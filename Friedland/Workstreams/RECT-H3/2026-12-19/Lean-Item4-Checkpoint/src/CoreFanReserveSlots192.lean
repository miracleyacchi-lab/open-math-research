import SmallWideCoreRoster149
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Basic

/-! CORE_FANS §3 zero reserve height: actual non-mark scalar coordinates
receive single private addresses on spare rows. Indices are shared by
core slots and the scalar basis, rather than independent allocations. -/
namespace RectangularH3.FortyEight.SmallWide

abbrev ReserveCell192 (mark : Fin k ↪ Fin p) :=
  { x : Fin p × Fin k // x.1 ≠ mark x.2 }

abbrev ReserveNonmark192 (mark : Fin k ↪ Fin p) (s : ℕ) :=
  (Fin s × Fin k) ⊕ ReserveCell192 mark

private def markedCellEquiv192 (mark : Fin k ↪ Fin p) :
    {x : Fin p × Fin k // x.1 = mark x.2} ≃ Fin k where
  toFun x := x.val.2
  invFun i := ⟨(mark i,i),rfl⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  right_inv := fun _ => rfl

theorem reserveCellCard192 (mark : Fin k ↪ Fin p) :
    Fintype.card (ReserveCell192 mark) = p*k-k := by
  change Fintype.card {x : Fin p × Fin k // ¬ x.1 = mark x.2} = _
  rw [Fintype.card_subtype_compl]
  rw [Fintype.card_congr (markedCellEquiv192 mark)]
  simp

/-- CORE_FANS's capacity inequality s*T≥(p+s-1)*k pays k cells
on each spare row before assigning any unmarked cell of the base. -/
theorem reserveExtraCapacity192 (mark : Fin k ↪ Fin p) {s T : ℕ}
    (hT : k≤T) (hp : 0<p) (cap : (p+s-1)*k≤s*T) :
    Fintype.card (ReserveCell192 mark) ≤ s*(T-k) := by
  rw [reserveCellCard192]
  have he : p+s-1=(p-1)+s := by omega
  rw [he,Nat.add_mul] at cap
  have hpk : (p-1)*k+k=p*k := by
    have he' : p-1+1=p := by omega
    calc
      _ = (p-1+1)*k := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [he']
  have hsk : s*(T-k)+s*k=s*T := by
    calc
      _ = s*(T-k+k) := by rw [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel hT]
  omega

noncomputable def reserveExtras192 (mark : Fin k ↪ Fin p) {s T : ℕ}
    (hT : k≤T) (hp : 0<p) (cap : (p+s-1)*k≤s*T) :
    ReserveCell192 mark ↪ (Fin s × Fin (T-k)) :=
  (Fintype.equivFin (ReserveCell192 mark)).toEmbedding.trans
    ((Fin.castLEEmb (reserveExtraCapacity192 mark hT hp cap)).trans
      finProdFinEquiv.symm.toEmbedding)

/-- The first k slots in each spare row are the row's own scalar cells;
the extra base cells receive disjoint slots in its remaining capacity. -/
def reserveAddress192 {s T : ℕ} {mark : Fin k ↪ Fin p} (hT : k≤T)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k)) :
    ReserveNonmark192 mark s ↪ Fin s × Fin T where
  toFun x := match x with
    | .inl (j,l) => (j,Fin.castLE hT l)
    | .inr y =>
        let w := extra y
        (w.1,⟨k+w.2.val,by have := w.2.isLt; omega⟩)
  inj' := by
    intro x y h
    rcases x with ⟨i,l⟩ | x <;> rcases y with ⟨j,m⟩ | y
    · change (i,Fin.castLE hT l)=(j,Fin.castLE hT m) at h
      have he := congrArg (fun q : Fin s × Fin T => q.2.val) h
      exact congrArg Sum.inl (Prod.ext (congrArg (fun q : Fin s × Fin T => q.1) h) (Fin.ext he))
    · have he := congrArg (fun q : Fin s × Fin T => q.2.val) h
      change l.val=k+(extra y).2.val at he
      exact False.elim (by have := l.isLt; omega)
    · have he := congrArg (fun q : Fin s × Fin T => q.2.val) h
      change k+(extra x).2.val=m.val at he
      exact False.elim (by have := m.isLt; omega)
    · have he₀ := congrArg Prod.fst h
      have he₁ := congrArg (fun q : Fin s × Fin T => q.2.val) h
      change k+(extra x).2.val=k+(extra y).2.val at he₁
      exact congrArg Sum.inr (extra.injective (Prod.ext he₀ (Fin.ext (by omega))))

/-- h actual distinct private core coordinates for each nonmark within
its assigned spare row. Projection to the first coordinate is exactly
the same row variable used to modify the scalar cell. -/
def reservePrivate192 {s T h B : ℕ} {mark : Fin k ↪ Fin p}
    (cap : T*h≤B) (hT : k≤T)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k)) :
    (ReserveNonmark192 mark s × Fin h) ↪ (Fin s × Fin B) where
  toFun x :=
    ((reserveAddress192 hT extra x.1).1,
      Fin.castLE cap (finProdFinEquiv ((reserveAddress192 hT extra x.1).2,x.2)))
  inj' := by
    intro x y hxy
    have h0 := congrArg Prod.fst hxy
    have h1 := congrArg (fun u : Fin s × Fin B => u.2.val) hxy
    have h2' : (finProdFinEquiv ((reserveAddress192 hT extra x.1).2,x.2) : Fin (T*h)) =
        finProdFinEquiv ((reserveAddress192 hT extra y.1).2,y.2) := Fin.ext h1
    have h2 : ((reserveAddress192 hT extra x.1).2,x.2) =
        ((reserveAddress192 hT extra y.1).2,y.2) := finProdFinEquiv.injective h2'
    exact Prod.ext ((reserveAddress192 hT extra).injective (Prod.ext h0 (congrArg (fun u : Fin T × Fin h => u.1) h2)))
      (congrArg (fun u : Fin T × Fin h => u.2) h2)

@[simp] theorem reservePrivate_row192 {s T h B : ℕ} {mark : Fin k ↪ Fin p}
    (cap : T*h≤B) (hT : k≤T) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (q : ReserveNonmark192 mark s) (j : Fin h) :
    (reservePrivate192 cap hT extra (q,j)).1=(reserveAddress192 hT extra q).1 := rfl

#print axioms reserveExtraCapacity192
#print axioms reservePrivate192
end RectangularH3.FortyEight.SmallWide
