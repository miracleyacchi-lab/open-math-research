import StarPhysical0338

namespace RectangularH3.StarBlocks0338
open Matrix
open scoped BigOperators

def sumCoord (b : ℕ) : Fin b ⊕ Fin 2 ≃ Fin (b+2) := finSumFinEquiv

def localRowIndex {b c : ℕ} : LocRows b c → TensorIndex 5 (b+2) (c+2)
  | (i,.inl (j,k)) => (i,sumCoord b (.inl j),sumCoord c (.inr k))
  | (i,.inr (.inl (j,k))) => (i,sumCoord b (.inr j),sumCoord c (.inl k))
  | (i,.inr (.inr (j,k))) => (i,sumCoord b (.inr j),sumCoord c (.inr k))

def localColEquiv (b c r : ℕ) : LocCols b c r ≃ ArmIndex 5 (b+2) (c+2) (r+5) :=
  Equiv.prodCongr finSumFinEquiv
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (sumCoord b) (sumCoord c)))

def localRowEquiv (b c : ℕ) : LocRows b c ≃ Fin (5*(b*2+(2*c+2*2))) :=
  (Equiv.prodCongr (Equiv.refl (Fin 5))
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)).trans
    finProdFinEquiv

def oneFrom {b c r : ℕ} (x : Fin (r+5) → Fin 5 → ℂ)
    (y : Fin (r+5) → Fin (b+2) → ℂ) (z : Fin (r+5) → Fin (c+2) → ℂ) : Marks b c r 1 ℂ where
  x0 t i := x (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) i
  y0 t i := y (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) (sumCoord b (.inl i))
  z0 t i := z (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) (sumCoord c (.inl i))
  x1 _ t i := x (finSumFinEquiv (.inr t : Fin r ⊕ Fin 5)) i
  y1 _ t i := y (finSumFinEquiv (.inr t : Fin r ⊕ Fin 5)) (sumCoord b i)
  z1 _ t i := z (finSumFinEquiv (.inr t : Fin r ⊕ Fin 5)) (sumCoord c i)

/-- Exact local projected tangent readback of the one-leaf physical seed. -/
theorem one_local_read {b c r : ℕ} (x : Fin (r+5)→Fin 5→ℂ)
    (y : Fin (r+5)→Fin (b+2)→ℂ) (z : Fin (r+5)→Fin (c+2)→ℂ)
    (hy : ∀ (t : Fin r) (i : Fin 2), y (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5))
      (sumCoord b (.inr i))=0)
    (hz : ∀ (t : Fin r) (i : Fin 2), z (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5))
      (sumCoord c (.inr i))=0) :
    ((phys (oneFrom x y z)).submatrix (row (.inr (.inl 0))) (col (.inr (.inl 0)))) =
    (tangentMatrix x y z).submatrix (localRowIndex (b:=b) (c:=c)) (localColEquiv b c r) := by
  ext u v
  change LocRows b c at u
  change LocCols b c r at v
  change phys (oneFrom x y z) (row (.inr (.inl 0)) u) (col (.inr (.inl 0)) v) =
    tangentMatrix x y z (localRowIndex u) (localColEquiv b c r v)
  rcases u with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩
  all_goals rcases v with ⟨t|t,s|s|s⟩
  all_goals try rcases s with s|s
  all_goals simp [phys,row,col,blk,gx,gy,gz,oneFrom,localRowIndex,localColEquiv,tangentMatrix]
  all_goals intro _
  all_goals first | exact Or.inl (hy _ _) | exact Or.inr (hz _ _) | exact Or.inr (hy _ _)

theorem one_core_read {b c r : ℕ} (x : Fin (r+5)→Fin 5→ℂ)
    (y : Fin (r+5)→Fin (b+2)→ℂ) (z : Fin (r+5)→Fin (c+2)→ℂ) :
    ((phys (oneFrom x y z)).submatrix (row (.inl ())) (col (.inl ()))) =
    tangentMatrix
      (fun t i => x (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) i)
      (fun t i => y (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) (sumCoord b (.inl i)))
      (fun t i => z (finSumFinEquiv (.inl t : Fin r ⊕ Fin 5)) (sumCoord c (.inl i))) := by
  ext u v
  change TensorIndex 5 b c at u
  change ArmIndex 5 b c r at v
  change phys (oneFrom x y z) (row (.inl ()) u) (col (.inl ()) v) = _
  rcases u with ⟨a,i,j⟩
  rcases v with ⟨t,k|k|k⟩ <;> simp [phys,row,col,gx,gy,gz,oneFrom,tangentMatrix]
  all_goals split_ifs <;> simp_all

#print axioms one_local_read
#print axioms one_core_read
end RectangularH3.StarBlocks0338
