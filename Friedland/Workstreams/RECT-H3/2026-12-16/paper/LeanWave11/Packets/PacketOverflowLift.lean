import PacketCharges

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {a b c r n m k l : ℕ} {J : Type*} [Fintype J]

theorem tail_cancel (g : Coords a) (q : Fin n → ℂ)
    (u : Fin n → Coords k) (v : Fin n → Coords l)
    (Y : Fin k → Coords b) (Z : Fin l → Coords c)
    (h : ∀ j p, ∑ t, u t j * v t p * q t = 0) :
    ∑ t, q t • box g (∑ j, u t j • Y j) (∑ p, v t p • Z p) = 0 := by
  funext ⟨i,j,p⟩
  simp only [box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  calc
    (∑ t, q t * (g i * ((∑ h, u t h * Y h j) * ∑ e, v t e * Z e p))) =
        ∑ h, ∑ e, (g i * Y h j * Z e p) * ∑ t, u t h * v t e * q t := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = 0 := by simp [h]

theorem own_last_mem (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (g : Coords a) {o : Type*} [Fintype o] (ix : o → Fin r)
    (hx : ∀ j, x (ix j)=g) (q : o → ℂ) (w : Coords c) :
    box g (∑ j, q j • y (ix j)) w ∈ tangentRows x y z := by
  change middleBox g w (∑ j, q j • y (ix j)) ∈ _
  rw [map_sum]
  simp_rw [map_smul]
  exact (tangentRows x y z).sum_mem fun j _ => (tangentRows x y z).smul_mem _ (by
    rw [← hx j]
    exact last_mem x y z _ _)

theorem own_middle_mem (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (g : Coords a) {o : Type*} [Fintype o] (ix : o → Fin r)
    (hx : ∀ j, x (ix j)=g) (q : o → ℂ) (w : Coords b) :
    box g w (∑ j, q j • z (ix j)) ∈ tangentRows x y z := by
  have he : box g w (∑ j, q j • z (ix j)) = ∑ j, q j • box g w (z (ix j)) := by
    funext p
    simp [box, Finset.mul_sum, mul_left_comm]
  rw [he]
  exact (tangentRows x y z).sum_mem fun j _ => (tangentRows x y z).smul_mem _ (by
    rw [← hx j]
    exact middle_mem x y z _ _)

variable (x f V : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (p : Plan J x f s)

/-- The correction is made before division, in every receiver at once. -/
theorem lift_joint (g : Coords a)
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
    driftMap x y z f s V p weights ∈ transfer x y z f s V := by
  apply overflow x y z f s V p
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

#print axioms tail_cancel
#print axioms lift_joint
end
end RectangularH3.Packet.Overflow
