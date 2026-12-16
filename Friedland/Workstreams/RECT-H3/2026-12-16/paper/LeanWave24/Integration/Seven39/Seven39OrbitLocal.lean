import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace RectangularH3.Seven39Orbit
open Matrix
theorem vander_onto {K : Type*} [Field K] {n : ℕ} (ω : Fin n → K)
    (hi : Function.Injective ω) (y : Fin n → K) :
    ∃ w : Fin n → K, ∀ i, (∑ j : Fin n,(ω i)^j.val * w j) = y i := by
  have h := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hs : Function.Surjective (Matrix.vandermonde ω).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨w,hw⟩ := hs y
  exact ⟨w, fun i => congrFun hw i⟩

theorem pow_class {K : Type*} [Monoid K] (ρ : K) {d : ℕ}
    (h : ρ^d=1) (n : ℕ) : ρ ^ n = ρ ^ (n%d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add,pow_mul,h,one_pow,one_mul]

def localX {K : Type*} [Monoid K] (ρ σ : K)
   (u v : Fin 7 → ℕ) (t : Fin 13 × Fin 10) (a : Fin 7) : K :=
  (ρ ^ u a)^t.1.val * (σ ^ v a)^t.2.val
def localY {K : Type*} [Monoid K] (σ : K)
   (b : Fin 3 → ℕ) (t : Fin 13 × Fin 10) (β : Fin 3) : K := (σ ^ b β)^t.2.val
def localZ {K : Type*} [Monoid K] (ρ : K)
   (c : Fin 4 → ℕ) (t : Fin 13 × Fin 10) (γ : Fin 4) : K := (ρ ^ c γ)^t.1.val

theorem local_from_incidence {K : Type*} [Field K] (ρ σ : K)
    (hr : ρ ^ 13=1) (hs : σ ^ 10=1) (hr0 : ρ≠0) (hs0 : σ≠0)
    (hρ : Function.Injective (fun l : Fin 13 => ρ^l.val))
    (hσ : Function.Injective (fun l : Fin 10 => σ^l.val))
    (u v : Fin 7→ℕ) (b : Fin 3→ℕ) (c : Fin 4→ℕ)
    (P : ∀ T : Fin 7→Fin 3→Fin 4→K,
      ∃ A : Fin 7→K, ∃ B : Fin 3→Fin 13→K, ∃ C : Fin 4→Fin 10→K,
        ∀ a β γ, A a + B β ⟨(u a+c γ)%13, by omega⟩ +
                       C γ ⟨(v a+b β)%10, by omega⟩ = T a β γ)
    (i : Fin 13) (j : Fin 10) (Q : Fin 7→Fin 3→Fin 4→K) :
    ∃ va : Fin 7→K, ∃ vb : Fin 13→Fin 3→K, ∃ vc : Fin 10→Fin 4→K,
      ∀ a β γ, va a * localY σ b (i,j) β * localZ ρ c (i,j) γ +
        (∑ s : Fin 13, localX ρ σ u v (s,j) a * vb s β * localZ ρ c (s,j) γ) +
        (∑ t : Fin 10, localX ρ σ u v (i,t) a * localY σ b (i,t) β * vc t γ)
        = Q a β γ := by
  let fi (a : Fin 7) (γ : Fin 4) : Fin 13 := ⟨(u a+c γ)%13, by omega⟩
  let fj (a : Fin 7) (β : Fin 3) : Fin 10 := ⟨(v a+b β)%10, by omega⟩
  let R (a : Fin 7) (γ : Fin 4) (s : Fin 13) := (ρ^(fi a γ).val)^s.val
  let S (a : Fin 7) (β : Fin 3) (t : Fin 10) := (σ^(fj a β).val)^t.val
  have main (a : Fin 7) (β : Fin 3) (γ : Fin 4) (s : Fin 13) (t : Fin 10) :
      localX ρ σ u v (s,t) a * localY σ b (s,t) β * localZ ρ c (s,t) γ =
        R a γ s * S a β t := by
    have hx : (ρ^u a)^s.val * (ρ^c γ)^s.val = R a γ s := by
      rw [← mul_pow, ← pow_add, pow_class ρ hr (u a+c γ)]
    have hy : (σ^v a)^t.val * (σ^b β)^t.val = S a β t := by
      rw [← mul_pow, ← pow_add, pow_class σ hs (v a+b β)]
    rw [← hx, ← hy]
    simp only [localX,localY,localZ]
    ring
  let M (a : Fin 7) (β : Fin 3) (γ : Fin 4) := R a γ i * S a β j
  have hM (a : Fin 7) (β : Fin 3) (γ : Fin 4) : M a β γ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr0)) (pow_ne_zero _ (pow_ne_zero _ hs0))
  obtain ⟨A,B,C,hABC⟩ := P (fun a β γ => Q a β γ / M a β γ)
  have bh (β : Fin 3) : ∃ w : Fin 13→K, ∀ f : Fin 13,
      (∑ s : Fin 13,(ρ ^ f.val)^s.val * w s) = (ρ ^ f.val)^i.val * B β f :=
    vander_onto _ hρ (fun f => (ρ^f.val)^i.val * B β f)
  have ch (γ : Fin 4) : ∃ w : Fin 10→K, ∀ f : Fin 10,
      (∑ t : Fin 10,(σ ^ f.val)^t.val * w t) = (σ ^ f.val)^j.val * C γ f :=
    vander_onto _ hσ (fun f => (σ^f.val)^j.val * C γ f)
  choose BW hBW using bh
  choose CW hCW using ch
  refine ⟨fun a => localX ρ σ u v (i,j) a * A a,
          fun s β => localY σ b (i,j) β * BW β s,
          fun t γ => localZ ρ c (i,j) γ * CW γ t, ?_⟩
  intro a β γ
  have hB : (∑ s : Fin 13, localX ρ σ u v (s,j) a *
        (localY σ b (i,j) β * BW β s) * localZ ρ c (s,j) γ) =
      M a β γ * B β (fi a γ) := by
    calc
      _ = ∑ s : Fin 13, S a β j * (R a γ s * BW β s) := by
        apply Finset.sum_congr rfl
        intro s _
        change localX ρ σ u v (s,j) a * (localY σ b (s,j) β * BW β s) *
           localZ ρ c (s,j) γ = _
        rw [show localX ρ σ u v (s,j) a * (localY σ b (s,j) β * BW β s) *
           localZ ρ c (s,j) γ =
             (localX ρ σ u v (s,j) a * localY σ b (s,j) β * localZ ρ c (s,j) γ) *
              BW β s by ring, main]
        ring
      _ = S a β j * ∑ s : Fin 13, R a γ s * BW β s := by rw [Finset.mul_sum]
      _ = _ := by
        have hh : (∑ s : Fin 13, R a γ s * BW β s) = R a γ i * B β (fi a γ) :=
          hBW β (fi a γ)
        rw [hh]
        dsimp only [M]
        ring
  have hC : (∑ t : Fin 10, localX ρ σ u v (i,t) a * localY σ b (i,t) β *
        (localZ ρ c (i,j) γ * CW γ t)) = M a β γ * C γ (fj a β) := by
    calc
      _ = ∑ t : Fin 10, R a γ i * (S a β t * CW γ t) := by
        apply Finset.sum_congr rfl
        intro t _
        change localX ρ σ u v (i,t) a * localY σ b (i,t) β *
           (localZ ρ c (i,t) γ * CW γ t) = _
        rw [← mul_assoc, main]
        ring
      _ = R a γ i * ∑ t : Fin 10, S a β t * CW γ t := by rw [Finset.mul_sum]
      _ = _ := by
        have hh : (∑ t : Fin 10, S a β t * CW γ t) = S a β j * C γ (fj a β) :=
          hCW γ (fj a β)
        rw [hh]
        dsimp only [M]
        ring
  rw [hB,hC]
  calc
    _ = M a β γ * (A a + B β (fi a γ) + C γ (fj a β)) := by
      rw [show (localX ρ σ u v (i,j) a * A a) * localY σ b (i,j) β *
           localZ ρ c (i,j) γ = (localX ρ σ u v (i,j) a * localY σ b (i,j) β *
             localZ ρ c (i,j) γ) * A a by ring, main]
      dsimp only [M]
      ring
    _ = _ := by
      have hh : A a + B β (fi a γ) + C γ (fj a β) = Q a β γ / M a β γ :=
        hABC a β γ
      rw [hh]
      field_simp [hM a β γ]

#print axioms vander_onto
#print axioms local_from_incidence
end RectangularH3.Seven39Orbit
