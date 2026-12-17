import CenteredFront100

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ}

def getSlice (H : Packet.Ambient a b c) (g : Fin a) :
    Matrix (Fin b) (Fin c) ℂ := fun j k => H (g,j,k)

theorem sum_slices (H : Packet.Ambient a b c) :
    (∑ g : Fin a, atSlice g (getSlice H g)) = H := by
  classical
  funext p
  simp only [Finset.sum_apply,atSlice,getSlice]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro g _ h
    simp [Ne.symm h]
  · simp

theorem global_front
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (s t : Fin a → ℕ)
    (L : ∀ g, Fin (s g) → Fin r) (N : ∀ g, Fin (t g) → Fin r)
    (hL : ∀ g i, x (L g i) = Pi.single g 1) (hN : ∀ g i, x (N g i) = Pi.single g 1)
    (F : ∀ g, Matrix (Fin b) (Fin (b-s g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (hf : ∀ g, Packet.QuotientSplit (labelRows y (L g)) (F g))
    (hg : ∀ g, Packet.QuotientSplit (labelRows z (N g)) (G g)) :
    LinearMap.ker (jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ)) ≤
      Packet.tangentRows x y z := by
  intro H hH
  have hφ : jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) H = 0 :=
    LinearMap.mem_ker.mp hH
  rw [←sum_slices H]
  apply (Packet.tangentRows x y z).sum_mem
  intro g _
  apply slice_front g x y z (L g) (N g) (hL g) (hN g) (hf g) (hg g)
  ext j k
  have hh := congrFun hφ ⟨g,j,k⟩
  change (∑ u : Fin b, ∑ v : Fin c,
      ((F g) u j * (G g) v k) * H (g,u,v)) = 0 at hh
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    getSlice,Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

#print axioms global_front
end
end RectangularH3.Centered.AmbientCharge
