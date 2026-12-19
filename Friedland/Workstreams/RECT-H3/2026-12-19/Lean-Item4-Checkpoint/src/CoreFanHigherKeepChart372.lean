import CoreFanHigherCandidateOpen371

/-! The chart-only probe and direct-sum rank seed need not coincide.
All exact marked-chart determinants and the full polynomial guard are
kept on the same generic raw matrices as the four rank conditions. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

theorem higherCandidate_keepChart372 {m d : ℕ} {Q : Type} [Fintype Q]
    (M₀ M₁ : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ)
    (hs : HigherCandidateRanks371 M₀)
    (R : HigherMarked365 m → Matrix Q Q ℂ)
    (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (g : MvPolynomial (HigherJointIndex365 m d Q) ℂ)
    (hp : ∀ j, (P j * M₁ j).det≠0)
    (hg : eval (higherAllMarkedGraph365 R P M₁) g≠0) :
    ∃ M : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ,
      HigherCandidateRanks371 M ∧ (∀ j, (P j * M j).det≠0) ∧
      eval (higherAllMarkedGraph365 R P M) g≠0 := by
  classical
  let σ := HigherJointIndex365 m d Q
  let N (j : HigherMarked365 m) : Matrix Q (Fin (d+1)) (MvPolynomial σ ℂ) := fun a b => X (j,a,b)
  let w : σ → ℂ := fun j => M₁ j.1 j.2.1 j.2.2
  let A (j : HigherMarked365 m) := (P j).map C * N j
  let den : MvPolynomial σ ℂ := ∏ j : HigherMarked365 m,(A j).det
  let read (z : σ → ℂ) := higherAllMarkedGraph365 R P (higherRawMarked371 z)
  let q (j : σ) := (A j.1).det
  let p (j : σ) := ((R j.1).map C * N j.1 * (A j.1).adjugate :
    Matrix Q (Fin (d+1)) (MvPolynomial σ ℂ)) j.2.1 j.2.2
  have hN (z : σ → ℂ) (i : HigherMarked365 m) : (N i).map (eval z) = higherRawMarked371 z i := by
    ext a b
    exact eval_X _
  have hD (z : σ → ℂ) (i : HigherMarked365 m) :
      eval z (A i).det=(P i * higherRawMarked371 z i).det := by
    rw [(eval z).map_det]
    change (((P i).map C * N i).map (eval z)).det = _
    have hP : ((P i).map C).map (eval z)=P i := by ext a b; simp
    rw [Matrix.map_mul,hP,hN]
  have hden (z : σ → ℂ) : eval z den≠0 ↔ ∀ i, (P i * higherRawMarked371 z i).det≠0 := by
    unfold den
    rw [map_prod,Finset.prod_ne_zero_iff]
    simp [hD]
  have hd : eval w den≠0 := (hden w).mpr hp
  have hq (j : σ) : eval w (q j)≠0 := by
    change eval w (A j.1).det≠0
    rw [hD]
    exact hp _
  have hRatio (z : σ → ℂ) (hz : eval z den≠0) (j : σ) :
      eval z (q j) * read z j = eval z (p j) := by
    have hh := (higherChartEval359 (R j.1) (P j.1) (N j.1) z j.2.1 j.2.2).2
    change eval z (p j) / eval z (q j) =
      higherChartRead359 (R j.1) (P j.1) ((N j.1).map (eval z)) j.2.1 j.2.2 at hh
    rw [hN] at hh
    have hq' : eval z (q j)≠0 := by
      change eval z (A j.1).det≠0
      rw [hD]
      exact (hden z).mp hz j.1
    rw [mul_comm]
    exact (eq_div_iff hq').mp hh.symm
  obtain ⟨G,hG,hkeep⟩ := higher_guard_pullback358 g read p q den w hd hq hRatio hg
  have hG₀ : Contact.Generic (fun z : σ → ℂ => eval z G≠0) :=
    ⟨G,fun h => hG (by simp [h]),fun _ h => h⟩
  obtain ⟨z,hz,hGz⟩ := ((higherCandidate_generic371 M₀ hs).and hG₀).nonempty
  have hk := hkeep z hGz
  exact ⟨higherRawMarked371 z,hz,(hden z).mp hk.1,hk.2⟩

#print axioms higherCandidate_keepChart372
end
end RectangularH3.FortyEight.SmallWide
