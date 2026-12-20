import G29KrylovRecurrence

namespace RectangularH3.Krylov
open Matrix
open scoped Matrix

/-- Tail recursion checks the moment before taking the next sparse step.
On success the returned state can start another chunk. -/
def checkChain {A B : Type*} [DecidableEq B] (step : A → A) (obs : A → B) :
    A → List B → Option A
  | w, [] => some w
  | w, b::bs => if obs w = b then checkChain step obs (step w) bs else none

def advance {A : Type*} (step : A → A) : A → ℕ → A
  | w, 0 => w
  | w, i+1 => advance step (step w) i

theorem advance_succ {A : Type*} (step : A → A) (w : A) (i : ℕ) :
    advance step w (i+1) = step (advance step w i) := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    change advance step (step w) (i+1) = step (advance step (step w) i)
    exact ih (step w)

theorem checkChain_sound {A B : Type*} [DecidableEq B] (step : A → A) (obs : A → B)
    (bs : List B) (w f : A) (hc : checkChain step obs w bs = some f) :
    f = advance step w bs.length ∧
      ∀ i (hi : i<bs.length), bs[i] = obs (advance step w i) := by
  induction bs generalizing w with
  | nil =>
    have hw : w=f := Option.some.inj hc
    exact ⟨hw.symm, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons b bs ih =>
    simp only [checkChain] at hc
    split at hc
    · rename_i hobs
      obtain ⟨hf,hb⟩ := ih (step w) hc
      refine ⟨hf, ?_⟩
      intro i hi
      cases i with
      | zero => exact hobs.symm
      | succ i => exact hb i (Nat.lt_of_succ_lt_succ hi)
    · contradiction

theorem checkChain_append {A B : Type*} [DecidableEq B] (step : A → A) (obs : A → B)
    (ls rs : List B) (w m f : A) (hL : checkChain step obs w ls = some m)
    (hR : checkChain step obs m rs = some f) :
    checkChain step obs w (ls++rs) = some f := by
  induction ls generalizing w with
  | nil =>
    have hw : w=m := Option.some.inj hL
    simpa only [List.nil_append, hw] using hR
  | cons b bs ih =>
    simp only [checkChain] at hL
    split at hL
    · rename_i hb
      simp only [List.cons_append, checkChain, hb, if_true]
      exact ih (step w) hL
    · contradiction

theorem advance_eq_pow {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (step : (Fin n → K) → (Fin n → K))
    (hstep : ∀ x, step x=N.mulVec x) (v : Fin n → K) (i : ℕ) :
    advance step v i = (N^i).mulVec v := by
  induction i with
  | zero => simp [advance]
  | succ i ih => rw [advance_succ, ih, hstep, pow_succ', Matrix.mulVec_mulVec]

theorem checkChain_moments {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (step : (Fin n → K) → (Fin n → K))
    (hstep : ∀ x, step x=N.mulVec x) (u v f : Fin n → K) (bs : List K)
    (hc : checkChain step (fun w => u ⬝ᵥ w) v bs=some f) :
    ∀ i (hi : i<bs.length), bs[i] = moments N u v i := by
  intro i hi
  exact ((checkChain_sound _ _ _ _ _ hc).2 i hi).trans (by rw [moments, advance_eq_pow N step hstep])

#print axioms checkChain_sound
#print axioms checkChain_moments
end RectangularH3.Krylov
