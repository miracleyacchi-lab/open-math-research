import BinPath28
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Use all m-th roots of unity to separate absolute cell exponents
modulo m. Distinctness of the eventual interpolation nodes is imposed
after this special fibre, by a separate polynomial open. -/
namespace RectangularH3.Four.Bins
noncomputable section
open scoped BigOperators
variable {k l m d : ℕ}

open Classical in
def hit (m l j : ℕ) (p : Fin k) : ℂ := if Touch m l j p then 1 else 0

def fibre (j : ℕ) (v : Cell k l → ℂ) (r : Fin m) : ℂ :=
  ∑ x, if pos x%m=r.val then hit m l j x.1*v x else 0

theorem pos_bound (x : Cell k l) : pos x<k*l := by
  have h := Nat.mul_le_mul_left l x.1.isLt
  rw [Nat.mul_succ,mul_comm l k] at h
  unfold pos
  omega

theorem fibre_clear (hm : 0<m) (hl : l≤m) (hd : k*l≤d*m)
    (v : Cell k l → ℂ) (h : ∀ j : Fin d, ∀ r : Fin m, fibre j.val v r=0) : v=0 := by
  let S := Finset.univ.filter (fun x => v x≠0)
  have mem (x) : x∈S ↔ v x≠0 := by simp [S]
  have step (x) (hx : x∈S) : ∃ y∈S, Link m x y := by
    by_contra hn
    let j : Fin d := ⟨pos x/m,(Nat.div_lt_iff_lt_mul hm).mpr ((pos_bound x).trans_le hd)⟩
    let r : Fin m := ⟨pos x%m,Nat.mod_lt _ hm⟩
    have hz := h j r
    unfold fibre at hz
    rw [Finset.sum_eq_single x] at hz
    · have ht : Touch m l j.val x.1 := ⟨x.2,rfl⟩
      rw [if_pos rfl,hit,if_pos ht,one_mul] at hz
      exact (mem x).mp hx hz
    · intro y _ hy
      by_cases hu : v y=0
      · simp [hu]
      by_cases hr : pos y%m=r.val
      · have ht : ¬ Touch m l j.val y.1 :=
          fun ht => hn ⟨y,(mem y).mpr hu,Ne.symm hy,hr.symm,ht⟩
        simp [hit,ht]
      · simp only [if_neg hr]
    · simp
  have hz := no_cycle hm hl S step
  funext x
  by_contra hh
  have hu := (mem x).mpr hh
  rw [hz] at hu
  exact Finset.notMem_empty x hu

theorem folded (hm : 0<m) (j : ℕ) (v : Cell k l → ℂ) (z : ℂ) (hz : z^m=1) :
    ∑ r : Fin m, z^r.val*fibre j v r = ∑ x, z^(pos x)*(hit m l j x.1*v x) := by
  simp only [fibre,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let t : Fin m := ⟨pos x%m,Nat.mod_lt _ hm⟩
  rw [Finset.sum_eq_single t]
  · rw [if_pos rfl,pow_eq_pow_mod (pos x) hz]
  · intro r _ hr
    rw [if_neg (fun he => hr (Fin.ext he.symm)),mul_zero]
  · simp

theorem roots (m : ℕ) (hm : 0<m) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ ∀ i, (z i)^m=1 := by
  have h := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨fun i => (Complex.exp (2 * Real.pi * Complex.I / m))^i.val,
    fun i j he => Fin.ext (h.pow_inj i.isLt j.isLt he),?_⟩
  intro i
  rw [←pow_mul,mul_comm i.val m,pow_mul,h.pow_eq_one,one_pow]

theorem fourier_clear (hm : 0<m) (hl : l≤m) (hd : k*l≤d*m)
    (v : Cell k l → ℂ) (z : Fin m → ℂ) (hi : Function.Injective z) (hz : ∀ i, (z i)^m=1)
    (h : ∀ j : Fin d, ∀ i, ∑ x, (z i)^(pos x)*(hit m l j.val x.1*v x)=0) : v=0 := by
  refine fibre_clear hm hl hd v ?_
  intro j
  have hv : (fibre j.val v : Fin m → ℂ)=0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi
    intro i
    exact (folded hm j.val v _ (hz i)).trans (h j i)
  exact fun i => congrFun hv i

#print axioms fibre_clear
#print axioms roots
#print axioms fourier_clear
end
end RectangularH3.Four.Bins
