import ThirdG7PairedSlotData2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial

/-- One code's physical matrix and all prior original donor labels. -/
structure G7RawPathChart (K I J : Type*) [Field K] (s : ℕ) where
  m : ℕ
  D : MvPolynomial (Fin m) K
  N : Matrix I J (Localization.Away D)
  X : Fin s → I → Localization.Away D
  Y : Fin s → J → Localization.Away D

variable {K I J : Type*} [Field K] {s m : ℕ}

/-- A new donor appended at the next original label. Every older rational
coefficient, including the rank-pivot matrix, is transported by one map. -/
noncomputable def G7RawPathChart.extend
    (C : G7RawPathChart K I J s) (d : MvPolynomial (Fin m) K)
    (g : Localization.Away C.D →+* Localization.Away d)
    (x : I → Localization.Away d) (y : J → Localization.Away d) :
    G7RawPathChart K I J (s+1) :=
  ⟨m, d, C.N.map g,
    Fin.lastCases x (fun j => g ∘ C.X j),
    Fin.lastCases y (fun j => g ∘ C.Y j)⟩

/-- Retain the original form and every older label when realizing the
branch's new donor. Only one actual old specialization is consumed. -/
theorem g7_raw_path_extend_readback
    (C : G7RawPathChart K I J s) (d : MvPolynomial (Fin m) K)
    (g : Localization.Away C.D →+* Localization.Away d)
    (x : I → Localization.Away d) (y : J → Localization.Away d)
    (z : Fin C.m → K) (hz : eval z C.D ≠ 0)
    (t : Fin m → K) (ht : eval t d ≠ 0)
    (M : Matrix I J K) (U : Fin (s+1) → I → K) (V : Fin (s+1) → J → K)
    (hN : C.N.map (g7PathEval C.D z hz) = M)
    (hX : ∀ j, g7PathEval C.D z hz ∘ C.X j = U j.castSucc)
    (hY : ∀ j, g7PathEval C.D z hz ∘ C.Y j = V j.castSucc)
    (hg : ∀ v, g7PathEval d t ht (g v) = g7PathEval C.D z hz v)
    (hx : g7PathEval d t ht ∘ x = U (Fin.last s))
    (hy : g7PathEval d t ht ∘ y = V (Fin.last s)) :
    let C' := C.extend d g x y
    let f : Localization.Away C'.D →ₐ[K] K := g7PathEval C'.D t ht
    C'.N.map f = M ∧
      (∀ j, f ∘ C'.X j = U j) ∧ (∀ j, f ∘ C'.Y j = V j) := by
  dsimp only
  constructor
  · rw [← hN]
    ext i j
    exact hg (C.N i j)
  · constructor
    · change ∀ j, g7PathEval d t ht ∘ Fin.lastCases x (fun i => g ∘ C.X i) j = U j
      intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩ | rfl
      · rw [Fin.lastCases_castSucc]
        exact (funext fun l => hg (C.X i l)).trans (hX i)
      · rw [Fin.lastCases_last]
        exact hx
    · change ∀ j, g7PathEval d t ht ∘ Fin.lastCases y (fun i => g ∘ C.Y i) j = V j
      intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩ | rfl
      · rw [Fin.lastCases_castSucc]
        exact (funext fun l => hg (C.Y i l)).trans (hY i)
      · rw [Fin.lastCases_last]
        exact hy

#print axioms g7_raw_path_extend_readback
end RectangularH3.ThirdG9
