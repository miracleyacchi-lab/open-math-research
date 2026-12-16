import ActualPencil28
import ActualThird28

/-! The genuine grid consequence of the opposed projection construction. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open OneSided
open scoped BigOperators
variable {m l k b D J : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

abbrev First := Fin 4 → ℂ
abbrev GF (P : Type*) (m l : ℕ) := Probes ℂ First (P → ℂ) (Third m l → ℂ)
def e (i : Fin 4) : First := pAxis i

variable (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ) (y Y : Fin m → P → ℂ)
theorem zero_actual (hi : Function.Injective t) (hm : 0<m)
    (hy : Bilateral t z u y Y) (hY : Bilateral t z u Y y)
    (F : GF P m l)
    (H : Annihilates F (tilted (e 0) (e 1) (e 2) t u 0) y (shear z))
    (K : Annihilates F (tilted (e 2) (e 3) (e 0) t u 0) Y (frame l))
    (E : Extra F (e 2) t u y (shear z)) (L : Extra F (e 0) t u Y (frame l)) :
    F=0 := by
  apply OneSided.Many.Symmetric.basis_injective
  rw [map_zero]
  funext r
  rcases r with ⟨x,p,v⟩
  have h := full_zero F (e 0) (e 1) (e 2) (e 3) t z u y Y hi hm hy hY H K E L (pAxis p) (pAxis v)
  fin_cases x
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem grid_both (hi : Function.Injective t) (hm : 0<m)
    (hy : Bilateral t z u y Y) (hY : Bilateral t z u Y y) (hb : Fintype.card P=b) :
    GridSpan 4 b (m+l) (2*m) := by
  obtain ⟨v,_,hv⟩ := perturb (e 0) (e 1) (e 2) (e 3) t u y Y (shear z) (frame l)
    Many.Symmetric.basisEval Many.Symmetric.basis_injective hi
    (zero_actual t z u y Y hi hm hy hY)
  have hc : Fintype.card (Third m l)=m+l := by simp [Third]
  have hr : Fintype.card (Fin m ⊕ Fin m)=2*m := by simp [two_mul]
  exact Twin.transported_grid hb hc hr
    (Sum.elim (tilted (e 0) (e 1) (e 2) t u v) (tilted (e 2) (e 3) (e 0) t u v))
    (Sum.elim y Y) (Sum.elim (shear z) (frame l))
    (fun F H => hv F
      ⟨fun i => H.armA (.inl i),fun i => H.armB (.inl i),fun i => H.armC (.inl i)⟩
      ⟨fun i => H.armA (.inr i),fun i => H.armB (.inr i),fun i => H.armC (.inr i)⟩)

theorem grid_shape (H : Shape b k l m D J) (hd : 0<D) :
    GridSpan 4 b (m+l) (2*m) := by
  classical
  obtain ⟨s,r,v,w,hi,hv,hw⟩ := both_realized H hd
  exact grid_both s r _ v w hi H.positive hv hw H.seat_card

theorem grid_bins (hl : 0<l) (hm : l≤m) (hb : b=k+D) (hM : m=b+D)
    (hd : 0<D) (lo : m<k*l) (hi : k*l≤(D+2)*m) :
    GridSpan 4 b (m+l) (2*m) := by
  obtain ⟨_,H⟩ := exists_shape hl hm hb hM lo hi
  exact grid_shape H hd

#print axioms zero_actual
#print axioms grid_both
#print axioms grid_bins
end
end RectangularH3.Four.Bins.Shape.Opposite
