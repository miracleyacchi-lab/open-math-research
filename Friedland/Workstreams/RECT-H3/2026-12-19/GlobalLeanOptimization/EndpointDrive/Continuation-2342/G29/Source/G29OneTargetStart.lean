import G29OneTargetColumnMap
import G29OneTargetAllocationFacts

namespace RectangularH3.G29OneTarget
open scoped BigOperators

private theorem M_le_47 (g : Fin 25) : M g.val ≤ 47 := by
  rcases (cyclic_dimensions g).1 with h|h <;> omega

/-- The two first banks in the fixed g-local chart are actual 47-component
columns. One bank uses the first M_g unit coordinates, while the other
uses the last M_prev coordinates, including all of the quotient tail. -/
def start_g (g : Fin 25) (j : Fin (M g.val)) : Fin 47 → ℂ :=
  Pi.single (Fin.castLE (M_le_47 g) j) 1

def lastOwnerCoordinate (n : Nat) (hn : n≤47) (j : Fin n) : Fin 47 :=
  ⟨47 - n + j.val, by omega⟩

def start_prev (g : Fin 25) (j : Fin (M g.val)) : Fin 47 → ℂ :=
  Pi.single (lastOwnerCoordinate (M g.val) (M_le_47 g) j) 1

def tailCoord (g : Fin 25) (l : Fin (K g.val)) : Fin 47 :=
  ⟨M g.val+l.val,
    by have h := M_le_47 g; have hl := l.isLt; unfold K at hl; omega⟩

def nativeStartProjection (g : Fin 25) : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (K g.val) → ℂ) where
  toFun x l := x (tailCoord g l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sum_columns_at {n : Nat} (e : Fin n → Fin 47) (f : Function.Injective e)
    (u : Fin n → ℂ) (j : Fin n) :
    columnMap (B := Fin 47 → ℂ) (fun t => Pi.single (e t) (1 : ℂ)) u (e j) = u j := by
  change ((∑ t, u t • Pi.single (e t) (1 : ℂ)) : Fin 47 → ℂ) (e j) = _
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have h : e j ≠ e b := fun h => hb (f h).symm
    simp [h]
  · simp

theorem start_g_injective (g : Fin 25) : Function.Injective (columnMap (start_g g)) := by
  intro a b h
  funext j
  have he : Function.Injective (Fin.castLE (M_le_47 g)) := fun _ _ he => Fin.ext (congrArg (fun z : Fin 47 => z.val) he)
  have h' := congrFun h (Fin.castLE (M_le_47 g) j)
  unfold start_g at h'
  rw [sum_columns_at _ he, sum_columns_at _ he] at h'
  exact h'

theorem start_prev_injective (g : Fin 25) : Function.Injective (columnMap (start_prev g)) := by
  intro a b h
  funext j
  have he : Function.Injective (lastOwnerCoordinate (M g.val) (M_le_47 g)) := by
    intro u v h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val h)
  have h' := congrFun h (lastOwnerCoordinate (M g.val) (M_le_47 g) j)
  unfold start_prev at h'
  rw [sum_columns_at _ he, sum_columns_at _ he] at h'
  exact h'

def previous_fin (g : Fin 25) : Fin 25 :=
  ⟨prev g.val, Nat.mod_lt _ (by decide)⟩

theorem native_start_surj (g : Fin 25) :
    Function.Surjective (fun u => nativeStartProjection g
      (columnMap (start_prev (previous_fin g)) u)) := by
  intro x
  let p := previous_fin g
  have hp : K g.val ≤ M p.val := by
    rcases (cyclic_dimensions g).2.1 with h1 | h1 <;>
      rcases (cyclic_dimensions p).1 with h2 | h2 <;> omega
  let lift : Fin (K g.val) → Fin (M p.val) :=
    fun l => ⟨M p.val-K g.val+l.val, by have h := l.isLt; omega⟩
  have ht (l) : lastOwnerCoordinate (M p.val) (M_le_47 p) (lift l) = tailCoord g l := by
    apply Fin.ext
    change 47-M p.val + (M p.val-K g.val+l.val) = M g.val+l.val
    have hg := M_le_47 g
    have hm := M_le_47 p
    unfold K at *
    omega
  refine ⟨fun j => if h : M p.val - K g.val ≤ j.val then
    x ⟨j.val-(M p.val-K g.val), by have hj := j.isLt; change j.val < M p.val at hj; omega⟩ else 0, ?_⟩
  funext l
  change columnMap (start_prev p) _ (tailCoord g l) = _
  rw [← ht l]
  have he : Function.Injective (lastOwnerCoordinate (M p.val) (M_le_47 p)) := by
    intro u v h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  unfold start_prev
  rw [sum_columns_at _ he]
  simp only [lift]
  rw [dif_pos (Nat.le_add_right _ _)]
  congr 1
  apply Fin.ext
  simp

#print axioms start_g_injective
#print axioms start_prev_injective
#print axioms native_start_surj
end RectangularH3.G29OneTarget
