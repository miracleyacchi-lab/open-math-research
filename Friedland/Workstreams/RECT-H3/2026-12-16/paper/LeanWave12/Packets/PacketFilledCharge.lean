import PacketOverflowActual

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {a b c r n m d k l : ℕ} {J : Type*} [Fintype J]

variable (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (p : Plan J x f s)

/-- The correction is made before division, in every receiver at once. -/
theorem lift_charge (g : Coords a)
    (ext : Fin n → Fin r) (inc : Fin m → Fin r) (q : Fin n → ℂ)
    (yp : Fin n → Coords b) (yo : Fin n → Coords b)
    (zt zo : Fin n → Coords c) (ip : Fin n → Fin m → ℂ)
    (hy : ∀ t, y (ext t) = yp t + yo t)
    (hz : ∀ t, z (ext t) = zt t + zo t + ∑ j, ip t j • z (inc j))
    (hlast : ∀ t, box g (yo t) (z (ext t)) ∈ tangentRows x y z)
    (hmiddle : ∀ t, box g (yp t) (zo t) ∈ tangentRows x y z)
    (hcancel : ∑ t, q t • box g (yp t) (zt t) = 0)
    (weights : J → ℂ)
    (hF : pivotMap x y z f s p weights -
      (∑ j, box g (∑ t, (q t * ip t j) • yp t) (z (inc j))) ∈ tangentRows x y z) :
    weights ∈ charges x y z f s p := by
  change pivotMap x y z f s p weights ∈ tangentRows x y z
  have hOrd : ∑ t, q t • box g (y (ext t)) (z (ext t)) ∈ tangentRows x y z :=
    (tangentRows x y z).sum_mem fun t _ => (tangentRows x y z).smul_mem _
      (first_mem x y z _ g)
  have hOwn : ∑ t, (q t • box g (yo t) (z (ext t)) +
      q t • box g (yp t) (zo t)) ∈ tangentRows x y z :=
    (tangentRows x y z).sum_mem fun t _ => (tangentRows x y z).add_mem
      ((tangentRows x y z).smul_mem _ (hlast t))
      ((tangentRows x y z).smul_mem _ (hmiddle t))
  have hFixed (t : Fin n) : q t • box g (y (ext t)) (z (ext t)) =
      (q t • box g (yo t) (z (ext t)) + q t • box g (yp t) (zo t)) +
      q t • box g (yp t) (zt t) +
      ∑ i, box g ((q t * ip t i) • yp t) (z (inc i)) := by
    funext ⟨i,j,k⟩
    simp only [box,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hy,hz]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    try simp only [Finset.mul_sum,Finset.sum_mul]
    ring_nf
    have hsum : q t * g i * yp t j * (∑ h, ip t h * z (inc h) k) =
        ∑ h, q t * g i * yp t j * ip t h * z (inc h) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsum]
    ring
  have hExpand : (∑ t, q t • box g (y (ext t)) (z (ext t))) =
      (∑ t, (q t • box g (yo t) (z (ext t)) +
        q t • box g (yp t) (zo t))) +
      (∑ t, q t • box g (yp t) (zt t)) +
      (∑ j, box g (∑ t, (q t * ip t j) • yp t) (z (inc j))) := by
    simp_rw [hFixed,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ t, middleBox g (z (inc j)) ((q t * ip t j) • yp t)) = _
    rw [← map_sum]
    rfl
  rw [hcancel,add_zero] at hExpand
  have hSub := (tangentRows x y z).sub_mem hOrd hOwn
  rw [hExpand,add_sub_cancel_left] at hSub
  simpa using (tangentRows x y z).add_mem hF hSub


section
omit [Fintype J]
theorem specified_charge
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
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
    w ∈ charges x y z f s (incoming_plan inc g hx hf hs) := by
  let A (i : Fin m) : Coords b := ∑ t, (q t * iz t i) • ∑ j, u t j • Y j
  have hzero (i : Fin m) : P ((∑ j, w (i,j) • y (inc j)) - A i)=0 := by
    rw [map_sub, hwP]
    exact sub_self _
  choose liftOwner hOwner using fun i => hP _ (hzero i)
  have hw (i : Fin m) : (∑ j, w (i,j) • y (inc j)) =
      A i + ∑ j, liftOwner i j • y (own j) := by
    rw [← hOwner,add_sub_cancel]
  apply lift_charge x f y z s _ g ext inc q
      (fun t => ∑ j, u t j • Y j) (fun t => ∑ j, oy t j • y (own j))
      (fun t => ∑ j, v t j • Z j) (fun t => ∑ j, oz t j • z (own j)) iz hy hz
  · exact fun t => own_last_mem x y z g own ho (oy t) (z (ext t))
  · exact fun t => own_middle_mem x y z g own ho (oz t) _
  · exact tail_cancel g q u v Y Z hq
  · exact pivot_lift_relation x f y z s inc own g hx hf hs ho w A liftOwner hw


end
#print axioms specified_charge
end
end RectangularH3.Packet.Overflow
