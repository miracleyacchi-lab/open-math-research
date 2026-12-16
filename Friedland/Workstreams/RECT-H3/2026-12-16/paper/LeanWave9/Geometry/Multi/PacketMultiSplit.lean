import PacketMultiPile
import PacketStarAlign

/-!
# A full destination can be isolated without making an independent pivot choice

The map aug is applied once to the raw vector of donor weights. Its
auxiliary terms are precisely the ordinary and last-leg rows. This
computes both isolated full rows and the true pivot relation.
-/
namespace RectangularH3.Packet.Multi
open Matrix Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r a b c : ℕ}
variable (G : Family m d r) (t : Fin m → ℂ) (u : ℕ)
    (x f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a)
    (δ : Fin d → Coords a) (g : Coords a)

structure Source : Prop where
  part : ∀ l, x (G.part l) = g
  src : ∀ l i, x (G.src l) = x (G.src i)
  full : ∀ j l, x (G.full j l) = δ j
  dest : ∀ i, f (G.src i) = ∑ j, δ j
  slope : ∀ i, s (G.src i) = t i
  motion : ∀ i, V (G.src i) = t i ^ u • g

variable {G t u x f s V δ g} (y : ListOf r b) (z : ListOf r c)

theorem Source.split (h : Source G t u x f s V δ g) (i : Fin m)
    (w : Aux m d → ℂ) (q : Fin d → Coords b)
    (hq : (aug G y i).mulVec w = fun p => q p.1 p.2) :
    (∑ j, box (δ j) (q j) (z (G.src i))) -
      (∑ l, w (.inl l) • pivot y z f (G.src i) (G.src l)) ∈ tangentRows x y z := by
  let A := ∑ l, w (.inl l) • y (G.src l)
  have he : (∑ l, w (.inl l) • pivot y z f (G.src i) (G.src l)) =
      ∑ j, middleBox (δ j) (z (G.src i)) A := by
    have hf : middleBox (f (G.src i)) (z (G.src i)) A =
        ∑ j, middleBox (δ j) (z (G.src i)) A := by
      change box _ _ _ = ∑ j, box (δ j) A _
      rw [h.dest]
      funext p
      simp only [box,Finset.sum_apply,Finset.sum_mul]
    rw [← hf]
    unfold A
    rw [map_sum]
    simp_rw [map_smul]
    rfl
  rw [he,← Finset.sum_sub_distrib]
  refine (tangentRows x y z).sum_mem fun j _ => ?_
  have hv : q j = A + w (.inr (j,none)) • y (G.src i) +
        ∑ l, w (.inr (j,some l)) • y (G.full j l) := by
    funext p
    exact (congrFun hq (j,p)).symm.trans (aug_sum G y i w j p)
  change middleBox (δ j) (z (G.src i)) (q j) - _ ∈ _
  rw [hv,map_add,map_add,map_smul,map_sum]
  simp_rw [map_smul]
  rw [add_assoc,add_sub_cancel_left]
  refine (tangentRows x y z).add_mem
    ((tangentRows x y z).smul_mem _ (first_mem x y z (G.src i) (δ j))) ?_
  rw [map_sum]
  simp_rw [map_smul]
  refine (tangentRows x y z).sum_mem fun l _ => (tangentRows x y z).smul_mem _ ?_
  rw [← h.full j l]
  exact last_mem x y z (G.full j l) _

theorem Source.kernel (h : Source G t u x f s V δ g) (i : Fin m)
    (w : Aux m d → ℂ) (hq : (aug G y i).mulVec w = 0) :
    ∑ l, w (.inl l) • pivot y z f (G.src i) (G.src l) ∈ tangentRows x y z := by
  have he := h.split y z i w 0 hq
  have hz (j : Fin d) : box (δ j) (0 : Coords b) (z (G.src i)) = 0 := by
    funext p; simp [box]
  simpa only [Pi.zero_apply,hz,Finset.sum_const_zero,zero_sub,Submodule.neg_mem_iff] using he

theorem Source.isolate (h : Source G t u x f s V δ g) (ht : Function.Injective t) (i : Fin m)
    (hA : Function.Surjective (aug G y i).mulVec)
    (j : Fin d) (v : Coords b) :
    box (δ j) v (z (G.src i)) ∈ transfer x y z f s V := by
  let q : Fin d → Coords b := fun p => if p=j then v else 0
  obtain ⟨w,hw⟩ := hA (fun p => q p.1 p.2)
  have hh := h.split y z i w q hw
  have hh' : ∑ l, w (.inl l) • pivot y z f (G.src i) (G.src l) ∈
      transfer x y z f s V := by
    refine (transfer x y z f s V).sum_mem fun l _ => (transfer x y z f s V).smul_mem _ ?_
    have hs : G.src l = G.src i ∨ s (G.src l) ≠ s (G.src i) := by
      by_cases he : l=i
      · exact .inl (congrArg G.src he)
      exact .inr (by rw [h.slope,h.slope]; exact ht.ne he)
    exact leading_mem (w:=drift y z s V (G.src i) (G.src l)) fun θ _ =>
      normalized_radial x y z f s V _ _ (h.src l i) ((h.dest l).trans (h.dest i).symm) hs θ
  have hv := (transfer x y z f s V).add_mem (base_transfer y z hh) hh'
  rw [sub_add_cancel,Finset.sum_eq_single j] at hv
  · simpa only [q,if_pos rfl] using hv
  · intro l _ hl
    funext p
    simp [q,hl,box]
  simp

end
#print axioms Source.kernel
#print axioms Source.isolate
end RectangularH3.Packet.Multi
