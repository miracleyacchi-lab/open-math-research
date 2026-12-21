import ThirdG7RawPrefixAppend2123

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe w
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] {s : ℕ}

def G7OriginalDiagonal (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K) : Prop :=
  ∀ i, dotProduct (X i) (M *ᵥ Y i) = 0

def G7OriginalStar (M : Matrix I J K) (sel : ℕ → Prop)
    (X : Fin s → I → K) (Y : Fin s → J → K) : Prop :=
  ∀ i j, i < j → sel i.val →
    dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0

structure G7OriginalRawLeg (C : G7RawPathChart K I J s) where
  m : ℕ
  D : MvPolynomial (Fin m) K
  G : Localization.Away C.D →+* Localization.Away D
  X : I → Localization.Away D
  Y : J → Localization.Away D

noncomputable def G7OriginalRawLeg.leaf (C : G7RawPathChart K I J s)
    (L : G7OriginalRawLeg C) : G7RawPathChart K I J (s+1) :=
  C.extend L.D L.G L.X L.Y

/-- Exact readback with no change of the labels. Pulling back a truncated
roster via castSucc is how the earlier original path is reused. -/
def G7OriginalPathRead (C : G7RawPathChart K I J s)
    (M : Matrix I J K) (X : Fin s → I → K) (Y : Fin s → J → K) : Prop :=
  ∃ (z : Fin C.m → K) (hz : eval z C.D ≠ 0),
    let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
    C.N.map f = M ∧ (∀ j, f ∘ C.X j = X j) ∧ (∀ j, f ∘ C.Y j = Y j)

def G7OriginalLegRead (C : G7RawPathChart K I J s) (L : G7OriginalRawLeg C)
    (z : Fin C.m → K) (hz : eval z C.D ≠ 0) (x : I → K) (y : J → K) : Prop :=
  ∃ (t : Fin L.m → K) (ht : eval t L.D ≠ 0),
    let f : Localization.Away L.D →ₐ[K] K := @g7PathEval K _ L.m L.D t ht
    f ∘ L.X = x ∧ f ∘ L.Y = y ∧
      ∀ v, f (L.G v) = g7PathEval C.D z hz v

/-- A finite continuation family at one literal donor level. Its
continuous completion data enter only the evaluation point, not the new
index; older donors and the form remain in the same coefficient ring. -/
theorem g7_finite_literal_donor_layer
    (C : Type w) [Fintype C] (F : C → G7RawPathChart K I J s)
    (H : C → Type w) [∀ c, Fintype (H c)] (L : ∀ c, H c → G7OriginalRawLeg (F c))
    (sel : ℕ → Prop) (Target : Matrix I J K → Prop)
    (hbase : ∀ M X Y, Target M → G7OriginalDiagonal M X Y → G7OriginalStar M sel X Y →
      ∃ c, G7OriginalPathRead (F c) M X Y)
    (hnext : ∀ c (M : Matrix I J K) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
      (z : Fin (F c).m → K) (hz : eval z (F c).D ≠ 0),
      (F c).N.map (g7PathEval (F c).D z hz) = M →
      (∀ j : Fin s, g7PathEval (F c).D z hz ∘ (F c).X j = X j.castSucc) →
      (∀ j : Fin s, g7PathEval (F c).D z hz ∘ (F c).Y j = Y j.castSucc) →
      Target M → G7OriginalDiagonal M X Y → G7OriginalStar M sel X Y →
      ∃ u, G7OriginalLegRead (F c) (L c u) z hz (X (Fin.last s)) (Y (Fin.last s))) :
    ∀ (M : Matrix I J K) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K),
      Target M → G7OriginalDiagonal M X Y → G7OriginalStar M sel X Y →
      ∃ q : Σ c, H c, G7OriginalPathRead (G7OriginalRawLeg.leaf (F q.1) (L q.1 q.2)) M X Y := by
  intro M X Y hT hdiag hstar
  let X₀ : Fin s → I → K := X ∘ Fin.castSucc
  let Y₀ : Fin s → J → K := Y ∘ Fin.castSucc
  have hd : G7OriginalDiagonal M X₀ Y₀ := fun i => hdiag i.castSucc
  have hs : G7OriginalStar M sel X₀ Y₀ := by
    intro i j hij hsel
    exact hstar i.castSucc j.castSucc (by exact hij) hsel
  obtain ⟨c,z,hz,hM,hX,hY⟩ := hbase M X₀ Y₀ hT hd hs
  obtain ⟨u,t,ht,hx,hy,hg⟩ := hnext c M X Y z hz hM hX hY hT hdiag hstar
  refine ⟨⟨c,u⟩,t,ht,?_⟩
  exact g7_raw_path_extend_readback (F c) (L c u).D (L c u).G
    (L c u).X (L c u).Y z hz t ht M X Y hM hX hY hg hx hy

#print axioms g7_finite_literal_donor_layer
end RectangularH3.ThirdG9
