import PacketBinAddress
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# G49A §1.2: the actual polynomial-bin rank via Fourier residues

At every m-th root ξ set t=ξ^e and z_x=ξ^x. The t's are allowed
to coincide in this *polynomial* calculation; the next module removes
collisions before any interpolation or divided differences are used.
Scaling the bin by a common monomial leaves the power ξ^p at cell p.
-/
namespace RectangularH3.Packet.Bin
open Finset Matrix

noncomputable section

variable {m e N n : ℕ}

theorem nodes (hm : 0<m) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ ∀ i, (z i)^m=1 := by
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hm.ne'⟩
  refine ⟨fun i => ζ^i.val,fun i j he => Fin.ext (hζ.pow_inj i.isLt j.isLt he),?_⟩
  intro i
  rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]

theorem residue_zero {z : Fin m → ℂ} (hm : 0<m) (hi : Function.Injective z)
    (hz : ∀ i, (z i)^m=1) (S : Finset ℕ) (X : ℕ → ℂ)
    (h : ∀ i, ∑ q ∈ S, (z i)^q * X q = 0) (p : ℕ) :
    ∑ q ∈ S with q%m=p%m, X q = 0 := by
  let r : ℕ → Fin m := fun q => ⟨q%m,Nat.mod_lt _ hm⟩
  let Y : Fin m → ℂ := fun j => ∑ q ∈ S with r q = j, X q
  have hY : Y = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi
    intro i
    rw [← h i,← Finset.sum_fiberwise S r (fun q => (z i)^q * X q)]
    apply Finset.sum_congr rfl
    intro j _
    unfold Y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← (mem_filter.mp hq).2]
    have hpow : (z i)^(q%m) = (z i)^q := by
      calc
        _ = (z i)^(q%m+m*(q/m)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    exact congrArg (fun a => a * X q) hpow
  simpa only [Y,r,Fin.mk.injEq,Pi.zero_apply] using congrFun hY (r p)

/-- This is exactly a vector-polynomial bin: one exponent per incident
column, zero for the first, and each third coordinate is the same at all bins. -/
def row (m e b q : ℕ) (t z : ℂ) : ℂ :=
  if touches m e b q then t^(q/e-b*m/e)*z^(q%e) else 0

theorem scaled {q b : ℕ} (he : 0<e) (h : touches m e b q) (z : ℂ) :
    (z^e)^(b*m/e) * row m e b q (z^e) z = z^q := by
  have hle : b*m/e ≤ q/e := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul he).2 h.2)
  rw [row,if_pos h,← mul_assoc,← pow_add,Nat.add_sub_of_le hle,← pow_mul,← pow_add,
    Nat.add_comm,Nat.mod_add_div]

theorem fourier_zero {z : Fin m → ℂ} (hm : 0<m) (he : 0<e) (hle : e≤m)
    (hi : Function.Injective z) (hz : ∀ i, (z i)^m=1)
    (hn : N≤n*m) (X : ℕ → ℂ)
    (h : ∀ b : Fin n, ∀ i : Fin m,
      ∑ q ∈ range N, row m e b.val q ((z i)^e) (z i) * X q = 0) :
    ∀ p<N, X p = 0 := by
  apply fun p hp => eliminate hm he hle X ?_ hp
  intro p hp
  have hb : p/m < n := (Nat.div_lt_iff_lt_mul hm).mpr (hp.trans_le hn)
  apply residue_zero hm hi hz (band N m e (p/m)) X _ p
  intro i
  have hx := congrArg (fun a => ((z i)^e)^(p/m*m/e) * a) (h ⟨p/m,hb⟩ i)
  dsimp only at hx
  rw [mul_zero,Finset.mul_sum] at hx
  refine Eq.trans ?_ hx
  unfold band
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hh : touches m e (p/m) q
  · rw [if_pos hh,← mul_assoc,scaled he hh]
  rw [if_neg hh,row,if_neg hh,zero_mul,mul_zero]

end
#print axioms nodes
#print axioms residue_zero
#print axioms fourier_zero
end RectangularH3.Packet.Bin
