import CenteredGlobalFront101

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ}

theorem slice_front_of_arms {s t : ℕ} (g : Fin a)
    (S : Submodule ℂ (Packet.Ambient a b c))
    (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (L : Fin s → Fin r) (N : Fin t → Fin r)
    (hL : ∀ i w, Packet.box (Pi.single g 1) (y (L i)) w ∈ S)
    (hN : ∀ i v, Packet.box (Pi.single g 1) v (z (N i)) ∈ S)
    {F : Matrix (Fin b) (Fin (b-s)) ℂ} {G : Matrix (Fin c) (Fin (c-t)) ℂ}
    (hf : Packet.QuotientSplit (labelRows y L) F)
    (hg : Packet.QuotientSplit (labelRows z N) G)
    (M : Matrix (Fin b) (Fin c) ℂ) (h : Fᵀ*M*G=0) :
    atSlice g M ∈ S := by
  obtain ⟨A,B,hM⟩ := two_factor_kernel hf hg M h
  have hA : (∑ i, Packet.box (Pi.single g 1) (y (L i)) (A i)) ∈ S :=
    S.sum_mem fun i _ => hL i _
  have hB : (∑ i, Packet.box (Pi.single g 1) (fun j => B j i) (z (N i))) ∈ S :=
    S.sum_mem fun i _ => hN i _
  convert S.add_mem hA hB using 1
  funext p
  by_cases he : p.1=g
  · simp only [atSlice,he,if_pos,hM,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      labelRows,Matrix.of_apply,Pi.add_apply,Finset.sum_apply,Packet.box,
      Pi.single_eq_same,one_mul]
  · simp [atSlice,he,Packet.box,Pi.single_eq_of_ne]

theorem global_front_of_arms
    (S : Submodule ℂ (Packet.Ambient a b c))
    (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (s t : Fin a → ℕ)
    (L : ∀ g, Fin (s g) → Fin r) (N : ∀ g, Fin (t g) → Fin r)
    (hL : ∀ g i w, Packet.box (Pi.single g 1) (y (L g i)) w ∈ S)
    (hN : ∀ g i v, Packet.box (Pi.single g 1) v (z (N g i)) ∈ S)
    (F : ∀ g, Matrix (Fin b) (Fin (b-s g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (hf : ∀ g, Packet.QuotientSplit (labelRows y (L g)) (F g))
    (hg : ∀ g, Packet.QuotientSplit (labelRows z (N g)) (G g)) :
    LinearMap.ker (jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ)) ≤ S := by
  intro H hH
  have hφ : jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) H = 0 :=
    LinearMap.mem_ker.mp hH
  rw [←sum_slices H]
  apply S.sum_mem
  intro g _
  apply slice_front_of_arms g S y z (L g) (N g) (hL g) (hN g) (hf g) (hg g)
  ext j k
  have hh := congrFun hφ ⟨g,j,k⟩
  change (∑ u : Fin b, ∑ v : Fin c,
      ((F g) u j * (G g) v k) * H (g,u,v)) = 0 at hh
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    getSlice,Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

#print axioms global_front_of_arms
end
end RectangularH3.Centered.AmbientCharge
