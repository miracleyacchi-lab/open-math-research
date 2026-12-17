import SliceOpen
import Target

/-!
# From simultaneous slice matrices to the literal three-arm map

Select t disjoint labels at each third-coordinate slice. Their third
factors are the corresponding basis vectors. The other third factors
may be zero: every pair product is still available in the third arm.
The choice of u and v extends along one embedding of ALL the assigned
slots, so one tuple of velocities solves all slices at once.
-/

namespace RectangularH3.Boundary
open MvPolynomial

variable {a b c r t : ℕ}

theorem slice_action (o : Fin t ↪ Fin r)
    (x : PairVar a b r → ℂ) (q : SliceCol a b r t → ℂ)
    (i : Fin a) (j : Fin b) :
    ((sliceMatrix a b o).map (eval x)).mulVec q (i,j) =
       (∑ d : Fin t, (q (.inl (d,.inl i)) * x (o d,.inr j) +
                      x (o d,.inl i) * q (.inl (d,.inr j)))) +
        ∑ p : Fin r, x (p,.inl i) * (x (p,.inr j) * q (.inr p)) := by
  change (∑ s : SliceCol a b r t, eval x (sliceMatrix a b o (i,j) s) * q s) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro d _
    rw [Fintype.sum_sum_type]
    simp only [sliceMatrix, apply_ite, eval_X, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [mul_comm (x (o d,.inr j))]
  · simp only [sliceMatrix, map_mul, eval_X, mul_assoc]

/-- Allocate t private labels in each of c slices. -/
theorem rectangular_slices (ha : t ≤ a) (hb : t ≤ b)
    (hslots : c*t ≤ r) (hn : (a-t)*(b-t) ≤ r-t) :
    ComplexSpan a b c r := by
  classical
  obtain ⟨slot⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  let o : Fin c → (Fin t ↪ Fin r) :=
    fun k => ⟨fun d => slot (k,d), fun _ _ h => congrArg Prod.snd (slot.injective h)⟩
  obtain ⟨p,hp⟩ := shared_slices o ha hb hn
  let x : Fin r → Fin a → ℂ := fun s i => p (s,.inl i)
  let y : Fin r → Fin b → ℂ := fun s j => p (s,.inr j)
  let z : Fin r → Fin c → ℂ := fun s k => if s ∈ Set.range (o k) then 1 else 0
  refine ⟨x,y,z,?_⟩
  intro T
  have hs (k : Fin c) : ∃ q : SliceCol a b r t → ℂ,
      ((sliceMatrix a b (o k)).map (eval p)).mulVec q =
        (fun ij => T ij.1 ij.2 k) := hp k _
  choose q hq using hs
  let u : Fin r → Fin a → ℂ := Function.extend slot
    (fun kd i => q kd.1 (.inl (kd.2,.inl i))) (fun _ _ => 0)
  let v : Fin r → Fin b → ℂ := Function.extend slot
    (fun kd j => q kd.1 (.inl (kd.2,.inr j))) (fun _ _ => 0)
  let w : Fin r → Fin c → ℂ := fun s k => q k (.inr s)
  have hu (k : Fin c) (d : Fin t) (i : Fin a) :
      u (o k d) i = q k (.inl (d,.inl i)) := by
    change u (slot (k,d)) i = _
    unfold u
    rw [slot.injective.extend_apply]
  have hv (k : Fin c) (d : Fin t) (j : Fin b) :
      v (o k d) j = q k (.inl (d,.inr j)) := by
    change v (slot (k,d)) j = _
    unfold v
    rw [slot.injective.extend_apply]
  refine ⟨u,v,w,?_⟩
  intro i j k
  rw [Finset.sum_add_distrib]
  have hm := congrFun (hq k) (i,j)
  rw [slice_action] at hm
  refine hm.symm.trans (congrArg (· + ∑ s : Fin r, x s i * (y s j * w s k)) ?_)
  apply Fintype.sum_of_injective (o k) (o k).injective
  · intro s hs
    have hz : z s k = 0 := if_neg hs
    simp only [hz,mul_zero,add_zero]
  · intro d
    have hz : z (o k d) k = 1 := if_pos (Set.mem_range_self d)
    rw [hu,hv,hz,mul_one,mul_one]

theorem rectangular_slices_grid (ha : t ≤ a) (hb : t ≤ b)
    (hslots : c*t ≤ r) (hn : (a-t)*(b-t) ≤ r-t) :
    GridSpan a b c r :=
  grid_of_complex (rectangular_slices ha hb hslots hn)

#print axioms slice_action
#print axioms rectangular_slices
#print axioms rectangular_slices_grid

end RectangularH3.Boundary
