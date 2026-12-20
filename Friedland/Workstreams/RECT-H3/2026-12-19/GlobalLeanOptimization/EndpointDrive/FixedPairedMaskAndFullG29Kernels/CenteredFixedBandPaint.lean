import CenteredFixedTokenMask
import CenteredPhysicalTicketRead

namespace RectangularH3.Centered

theorem fixedTokenBlocks_length {N f k n T : ℕ} (hkn : k ≤ n)
    (hT : T ≤ k*(n-k)) (hfn : f+n ≤ N) (forcedBit : Bool) :
    (expandBits (literalTokenBlocks N f (T/k) k (T%k) forcedBit)).length = N := by
  have h := literalTokenRuns_fit hkn hT
  have hr : T%k ≤ k := by
    by_cases hz : k=0
    · subst k
      have ht : T=0 := by simpa using hT
      simp [ht]
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
  simp [expandBits, literalTokenBlocks]
  omega

theorem fixedTokenBlocks_admissible {N f k n T d : ℕ} (hkn : k ≤ n)
    (hT : T ≤ k*(n-k)) (hn : f+n ≤ d) (forcedBit : Bool) :
    admissibleBlocks d 0 (literalTokenBlocks N f (T/k) k (T%k) forcedBit) := by
  have h := literalTokenRuns_fit hkn hT
  have hr : T%k ≤ k := by
    by_cases hz : k=0
    · subst k
      have ht : T=0 := by simpa using hT
      simp [ht]
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
  simp [literalTokenBlocks, admissibleBlocks]
  omega

/-- Read the same selected coordinates as the clipped physical paint. -/
theorem fixedTokenBlocks_eq_bandFlags {N f k n T d : ℕ} (hkn : k ≤ n)
    (hT : T ≤ k*(n-k)) (hfn : f+n ≤ N) (forcedBit : Bool) (flag : ℕ → Bool)
    (hpaint : ∀ j, j < N → ((j < d ∧ flag j = true) ↔
       (forcedBit = true ∧ j < f) ∨ ∃ i : Fin k, j = f+(fixedTokenPick hkn hT i).val)) :
    expandBits (literalTokenBlocks N f (T/k) k (T%k) forcedBit) = bandFlags flag d N := by
  have hlen := fixedTokenBlocks_length hkn hT hfn forcedBit
  have hlen' : (bandFlags flag d N).length = N := by simp [bandFlags]
  apply List.ext_getElem (hlen.trans hlen'.symm)
  intro j hj hj'
  have hjN : j < N := by simpa [hlen] using hj
  have hread := fixedTokenBlocks_read (j:=j) hkn hT forcedBit (N:=N) (f:=f)
  rw [List.getElem?_eq_getElem hj, Option.some.injEq, ← hpaint j hjN] at hread
  have hf : (bandFlags flag d N)[j] = (decide (j<d) && flag j) := by
    simp [bandFlags]
  have hb : (bandFlags flag d N)[j] = true ↔ j<d ∧ flag j = true := by
    rw [hf, Bool.and_eq_true, decide_eq_true_eq]
  have hh := hread.trans hb.symm
  cases hbit : (expandBits (literalTokenBlocks N f (T/k) k (T%k) forcedBit))[j] <;>
    cases hbit' : (bandFlags flag d N)[j] <;> simp_all

#print axioms fixedTokenBlocks_eq_bandFlags
#print axioms fixedTokenBlocks_admissible
end RectangularH3.Centered
