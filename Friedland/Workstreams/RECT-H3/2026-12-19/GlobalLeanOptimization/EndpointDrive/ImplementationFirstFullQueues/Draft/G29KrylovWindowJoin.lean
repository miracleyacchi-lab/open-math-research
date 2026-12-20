import G29KrylovTemporalBatch

namespace RectangularH3.Krylov
open Matrix
open scoped Matrix

def TemporalWindow {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (s : ℕ → K)
    (lo hi : ℕ) (first last : Fin n → K) : Prop :=
  ∀ v : Fin n → K, first = (N^lo).mulVec v →
    last = (N^hi).mulVec v ∧
      ∀ t, lo≤t → t<hi → s t=moments N u v t

theorem temporalWindow_join {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (s : ℕ → K)
    {lo mid hi : ℕ} {a b c d : Fin n → K}
    (left : TemporalWindow N u s lo mid a b)
    (right : TemporalWindow N u s mid hi c d) (same : c=b) :
    TemporalWindow N u s lo hi a d := by
  intro v h
  obtain ⟨hm,hl⟩ := left v h
  obtain ⟨he,hr⟩ := right v (same.trans hm)
  refine ⟨he,?_⟩
  intro t ht hh
  by_cases ht' : t<mid
  · exact hl t ht ht'
  · exact hr t (by omega) hh

theorem temporalWindow_moments {K : Type*} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (u : Fin n → K) (s : ℕ → K)
    {m : ℕ} {v last : Fin n → K} (h : TemporalWindow N u s 0 m v last) :
    ∀ i<m, s i = moments N u v i := by
  have h0 : v = (N^0).mulVec v := by simp
  exact fun i hi => (h v h0).2 i (Nat.zero_le _) hi

#print axioms temporalWindow_join
#print axioms temporalWindow_moments
end RectangularH3.Krylov
