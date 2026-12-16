import PacketOverflowPivot

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {a b c r n m d k l : ℕ}

theorem specified_actual
    (x f V : ListOf r a) (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (P : Coords b →ₗ[ℂ] Coords k)
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (Y : Fin k → Coords b) (Z : Fin l → Coords c)
    (u : Fin n → Coords k) (v : Fin n → Coords l)
    (oy oz : Fin n → Coords d) (iz : Fin n → Coords m)
    (hy : ∀ t, y (ext t) = (∑ j, u t j • Y j) + ∑ j, oy t j • y (own j))
    (hz : ∀ t, z (ext t) = (∑ j, v t j • Z j) +
      (∑ j, oz t j • z (own j)) + ∑ j, iz t j • z (inc j))
    (q : Fin n → ℂ) (hq : ∀ j p, ∑ t, u t j * v t p * q t = 0)
    (w : Fin m × Fin m → ℂ)
    (hwP : ∀ i, P (∑ j, w (i,j) • y (inc j)) =
        P (∑ t, (q t * iz t i) • ∑ j, u t j • Y j)) :
    driftMap x y z f s V (incoming_plan inc g hx hf hs) w ∈ transfer x y z f s V := by
  let A (i : Fin m) : Coords b := ∑ t, (q t * iz t i) • ∑ j, u t j • Y j
  have hzero (i : Fin m) : P ((∑ j, w (i,j) • y (inc j)) - A i)=0 := by
    rw [map_sub, hwP]
    exact sub_self _
  choose liftOwner hOwner using fun i => hP _ (hzero i)
  have hw (i : Fin m) : (∑ j, w (i,j) • y (inc j)) =
      A i + ∑ j, liftOwner i j • y (own j) := by
    rw [← hOwner,add_sub_cancel]
  apply lift_joint x f V y z s _ g ext inc q
      (fun t => ∑ j, u t j • Y j) (fun t => ∑ j, oy t j • y (own j))
      (fun t => ∑ j, v t j • Z j) (fun t => ∑ j, oz t j • z (own j)) iz hy hz
  · exact fun t => own_last_mem x y z g own ho (oy t) (z (ext t))
  · exact fun t => own_middle_mem x y z g own ho (oz t) _
  · exact tail_cancel g q u v Y Z hq
  · exact pivot_lift_relation x f y z s inc own g hx hf hs ho w A liftOwner hw

theorem actual_from_dependency
    (x f V : ListOf r a) (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (P : Coords b →ₗ[ℂ] Coords k)
    (hF : Function.Surjective (fun w : Coords m => P (∑ j, w j • y (inc j))))
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (Y : Fin k → Coords b) (Z : Fin l → Coords c)
    (u : Fin n → Coords k) (v : Fin n → Coords l)
    (oy oz : Fin n → Coords d) (iz : Fin n → Coords m)
    (hy : ∀ t, y (ext t) = (∑ j, u t j • Y j) + ∑ j, oy t j • y (own j))
    (hz : ∀ t, z (ext t) = (∑ j, v t j • Z j) +
      (∑ j, oz t j • z (own j)) + ∑ j, iz t j • z (inc j))
    (q : Fin n → ℂ) (hq : ∀ j p, ∑ t, u t j * v t p * q t = 0) :
    let p := incoming_plan inc g hx hf hs
    ∃ w : Fin m × Fin m → ℂ,
      (∀ i, P (∑ j, w (i,j) • y (inc j)) =
        P (∑ t, (q t * iz t i) • ∑ j, u t j • Y j)) ∧
      driftMap x y z f s V p w ∈ transfer x y z f s V := by
  let A (i : Fin m) : Coords b := ∑ t, (q t * iz t i) • ∑ j, u t j • Y j
  obtain ⟨w,liftOwner,hPactual,hw⟩ := choose_pivot_lifts P _ _ hF hP A
  refine ⟨w, hPactual, ?_⟩
  exact specified_actual x f V y z s ext inc own g hx hf hs ho P hP Y Z u v
    oy oz iz hy hz q hq w hPactual

#print axioms specified_actual
#print axioms actual_from_dependency
end
end RectangularH3.Packet.Overflow
