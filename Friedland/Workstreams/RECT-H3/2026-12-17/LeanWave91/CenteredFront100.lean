import CenteredTwoFactor99
import CenteredAmbientGrid97

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ}

def atSlice (g : Fin a) (M : Matrix (Fin b) (Fin c) ℂ) : Packet.Ambient a b c :=
  fun p => if p.1=g then M p.2.1 p.2.2 else 0

theorem slice_front {s t : ℕ} (g : Fin a)
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (L : Fin s → Fin r) (N : Fin t → Fin r)
    (hL : ∀ i, x (L i) = Pi.single g 1) (hN : ∀ i, x (N i) = Pi.single g 1)
    {F : Matrix (Fin b) (Fin (b-s)) ℂ} {G : Matrix (Fin c) (Fin (c-t)) ℂ}
    (hf : Packet.QuotientSplit (labelRows y L) F)
    (hg : Packet.QuotientSplit (labelRows z N) G)
    (M : Matrix (Fin b) (Fin c) ℂ) (h : Fᵀ*M*G=0) :
    atSlice g M ∈ Packet.tangentRows x y z := by
  obtain ⟨A,B,hM⟩ := two_factor_kernel hf hg M h
  have hA : (∑ i, Packet.box (x (L i)) (y (L i)) (A i)) ∈ Packet.tangentRows x y z :=
    (Packet.tangentRows x y z).sum_mem fun i _ => Packet.last_mem x y z (L i) (A i)
  have hB : (∑ i, Packet.box (x (N i)) (fun j => B j i) (z (N i))) ∈
      Packet.tangentRows x y z :=
    (Packet.tangentRows x y z).sum_mem fun i _ => Packet.middle_mem x y z (N i) _
  convert (Packet.tangentRows x y z).add_mem hA hB using 1
  funext p
  by_cases he : p.1=g
  · simp only [atSlice,he,if_pos,hM,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      labelRows,Matrix.of_apply,Pi.add_apply,Finset.sum_apply,Packet.box,hL,hN,
      Pi.single_eq_same,one_mul]
  · simp [atSlice,he,Packet.box,hL,hN,Pi.single_eq_of_ne]

#print axioms slice_front
end
end RectangularH3.Centered.AmbientCharge
