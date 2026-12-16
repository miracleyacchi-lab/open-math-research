import PacketMultiColumns

/-!
# A simultaneous raw full-receiver stack with independent ordinary channels
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r b k n : ℕ} {t : Fin m → ℂ}

structure Family (m d r : ℕ) where
  src : Fin m → Fin r
  full : Fin d → Fin m → Fin r
  part : Fin m → Fin r

abbrev Aux (m d : ℕ) := Fin m ⊕ (Fin d × Option (Fin m))

variable (G : Family m d r)

def aug {R : Type*} [Zero R] (y : Fin r → Fin b → R) (i : Fin m) :
    Matrix (Fin d × Fin b) (Aux m d) R :=
  Matrix.of fun p => Sum.elim (fun l => y (G.src l) p.2) (fun h =>
    if h.1 = p.1 then y (h.2.elim (G.src i) (G.full h.1)) p.2 else 0)

variable (y : ListOf r b)

theorem aug_sum (i : Fin m) (w : Aux m d → ℂ) (j : Fin d) (p : Fin b) :
    (aug G y i).mulVec w (j,p) =
      ((∑ l, w (.inl l) • y (G.src l)) + w (.inr (j,none)) • y (G.src i) +
        ∑ l, w (.inr (j,some l)) • y (G.full j l)) p := by
  simp only [Matrix.mulVec_apply_eq_sum,Aux,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_option,aug,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Option.elim,
    Finset.sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  simp [Finset.sum_add_distrib,Finset.sum_ite_irrel,mul_comm,add_assoc]

variable (E : Fin m ⊕ Fin k ≃ Fin b) (e : Option (Fin (k-1)) ≃ Fin k)
    (U : Stack m d k)
    (hs : ∀ l, y (G.src l) = donor E l)
    (hf : ∀ j l, y (G.full j l) = graph E (image e U j) l)

include hs hf in
theorem solve (i : Fin m) (w : Fin m → ℂ) (c : Fin d → ℂ) (v : Fin d × Fin b → ℂ)
    (hx : ∀ j, ∑ l, w l • image e U j l + c j • image e U j i =
      projection E (image e U j) (fun p => v (j,p))) :
    ∃ u, (aug G y i).mulVec u = v ∧ ∀ l, u (.inl l) = w l := by
  let R (j : Fin d) := (fun p => v (j,p)) -
    ((∑ l, w l • y (G.src l)) + c j • y (G.src i))
  have hR (j : Fin d) : projection E (image e U j) (R j) = 0 := by
    unfold R
    rw [map_sub,map_add,map_sum]
    simp_rw [map_smul,hs,project_donor]
    exact sub_eq_zero.mpr (hx j).symm
  let u : Aux m d → ℂ := Sum.elim w (fun ju =>
    ju.2.elim (c ju.1) (fun l => R ju.1 (E (.inl l))))
  refine ⟨u,?_,fun _ => rfl⟩
  funext p
  obtain ⟨j,p⟩ := p
  rw [aug_sum]
  change ((∑ l, w l • y (G.src l)) + c j • y (G.src i) +
    ∑ l, R j (E (.inl l)) • y (G.full j l)) p = v (j,p)
  simp_rw [hf]
  rw [graph_recover _ _ _ (hR j)]
  unfold R
  rw [add_sub_cancel]

include hs hf in
theorem pile_surj (ho : ∀ i, U i none = 1) (hu : Function.Surjective U.vecMul)
    (i : Fin m) : Function.Surjective (aug G y i).mulVec := by
  intro v
  obtain ⟨w,c,hx⟩ := channel_onto e U ho hu i
    (fun j => projection E (image e U j) (fun p => v (j,p)))
  obtain ⟨u,h,_⟩ := solve G y E e U hs hf i w c v hx
  exact ⟨u,h⟩

include hs hf in
theorem pile_seed (L : Bin.Layout m n) (M : Markers t)
    (hw : ∀ j, vecMul (mark L M j) U = 0) (i : Fin m) :
    ∃ W : Matrix (Aux m d) (Fin n) ℂ, aug G y i * W = 0 ∧
      ∀ l j, W (.inl l) j = mark L M j l := by
  have he (j : Fin n) := solve G y E e U hs hf i (mark L M j) 0 0 (by
    intro p
    rw [image_kernel e U _ (hw j)]
    simp
    exact (map_zero (projection E (image e U p))).symm)
  choose w he hw' using he
  refine ⟨Matrix.of (fun q j => w j q),?_,fun l j => hw' j l⟩
  ext p j
  exact congrFun (he j) p

end
#print axioms pile_surj
#print axioms pile_seed
end RectangularH3.Packet.Multi
