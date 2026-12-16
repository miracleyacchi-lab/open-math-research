import PacketOverflowLift

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {a b c r m d : ℕ}

def incoming_plan {x f : ListOf r a} {s : Fin r → ℂ}
    (inc : Fin m → Fin r) (g : Coords a)
    (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g)
    (hs : Function.Injective (s ∘ inc)) :
    Plan (Fin m × Fin m) x f s where
  eval ij := inc ij.1
  mid ij := inc ij.2
  owner ij := hx ij.2 ij.1
  dest ij := (hf ij.2).trans (hf ij.1).symm
  slope ij := by
    by_cases h : ij.2=ij.1
    · exact Or.inl (congrArg inc h)
    · exact Or.inr (hs.ne h)

theorem pivot_lift_relation
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a)
    (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g)
    (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (w : Fin m × Fin m → ℂ) (v : Fin m → Coords b)
    (u : Fin m → Fin d → ℂ)
    (hw : ∀ i, (∑ j, w (i,j) • y (inc j)) = v i + ∑ j, u i j • y (own j)) :
    pivotMap x y z f s (incoming_plan inc g hx hf hs) w -
      (∑ i, box g (v i) (z (inc i))) ∈ tangentRows x y z := by
  have hp : pivotMap x y z f s (incoming_plan inc g hx hf hs) w =
      ∑ i, middleBox g (z (inc i)) (∑ j, w (i,j) • y (inc j)) := by
    change ∑ ij : Fin m × Fin m, w ij • box (f (inc ij.1)) (y (inc ij.2)) (z (inc ij.1)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [hf,map_sum,map_smul]
    rfl
  rw [hp,← Finset.sum_sub_distrib]
  refine (tangentRows x y z).sum_mem fun i _ => ?_
  change middleBox g (z (inc i)) (∑ j, w (i,j) • y (inc j)) -
      middleBox g (z (inc i)) (v i) ∈ _
  rw [hw,map_add,add_sub_cancel_left]
  exact own_last_mem x y z g own ho (u i) (z (inc i))

theorem choose_pivot_lifts {k : ℕ} (P : Coords b →ₗ[ℂ] Coords k)
    (Y : Fin m → Coords b) (O : Fin d → Coords b)
    (hF : Function.Surjective (fun w : Coords m => P (∑ j, w j • Y j)))
    (hP : ∀ y, P y=0 → ∃ u : Coords d, y=∑ j, u j • O j)
    (v : Fin m → Coords b) :
    ∃ w : Fin m × Fin m → ℂ, ∃ u : Fin m → Fin d → ℂ,
      (∀ i, P (∑ j, w (i,j) • Y j) = P (v i)) ∧
      (∀ i, (∑ j, w (i,j) • Y j) = v i + ∑ j, u i j • O j) := by
  choose w hw using fun i => hF (P (v i))
  change ∀ i, P (∑ j, w i j • Y j) = P (v i) at hw
  have h (i : Fin m) : P ((∑ j, w i j • Y j) - v i)=0 := by
    rw [map_sub,hw,sub_self]
  choose u hu using fun i => hP _ (h i)
  refine ⟨fun ij => w ij.1 ij.2,u,hw,fun i => ?_⟩
  rw [← hu, add_sub_cancel]

#print axioms pivot_lift_relation
#print axioms choose_pivot_lifts
end
end RectangularH3.Packet.Overflow
