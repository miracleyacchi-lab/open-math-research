import ResearchVerification.Friedland.SquareH2.EvenReducedCertificate

/-! Exact compact representation of the long factors in reduced certificates.
The actual ReducedData and all algebraic soundness lemmas are unchanged.
Only the finite evaluation path is replaced. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedCompactFactors
open EvenLiteralCertificate EvenReducedCertificate
variable {r m : ℕ}

/-- Row-major order, exactly as valueAt. -/
def flat (f : Fin r → Fin m → ℤ) : Array ℤ :=
  (List.ofFn (fun i : Fin (r*m) =>
    f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)).toArray

theorem valueAt_flat (f : Fin r → Fin m → ℤ) (t : Fin r) (j : Fin m) :
    valueAt (flat f) m t.val j.val = f t j := by
  let i : Fin (r*m) := finProdFinEquiv (t,j)
  have hi : i.val=t.val*m+j.val := by
    simp only [i,finProdFinEquiv_apply_val]
    ring
  have hsize : i.val < (flat f).size := by
    simpa only [flat,List.size_toArray,List.length_ofFn] using i.isLt
  unfold valueAt
  rw [← hi]
  rw [getElem?_pos _ _ hsize]
  change ((List.ofFn (fun k : Fin (r*m) =>
    f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).toArray)[i.val]'hsize=_
  rw [List.getElem_toArray,List.getElem_ofFn]
  change f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2=_
  simp only [i,Equiv.symm_apply_apply]

/-- A packed row per original point, rather than a flat long-factor array. -/
def packedFactor (rows : Array ℕ) (t : Fin r) (j : Fin m) : ℤ :=
  ((rows[t.val]?.getD 0 / 1009^j.val)%1009 : ℕ)

def withFactors (D : ReducedData) (Y Z : Fin r → Fin m → ℤ) : ReducedData :=
  { D with factors := { D.factors with yy := flat Y, zz := flat Z } }

theorem y_withFactors (D : ReducedData) (Y Z : Fin r → Fin m → ℤ) :
    yInt (withFactors D Y Z).factors = Y := by
  funext t j
  exact valueAt_flat Y t j

theorem z_withFactors (D : ReducedData) (Y Z : Fin r → Fin m → ℤ) :
    zInt (withFactors D Y Z).factors = Z := by
  funext t j
  exact valueAt_flat Z t j

def entryWith (L : Layout) (D : Data) (b : ℕ)
    (Y Z : Fin r → Fin m → ℤ) (q : Row m) (c : Col r m) : ℤ :=
  match c with
  | .inl (t,.inl i) => if i=q.1 then Y t q.2.1*Z t q.2.2 else 0
  | .inl (t,.inr (.inl j)) =>
      if owner L t=b ∧ j=q.2.1 then xInt L D b t q.1*Z t q.2.2 else 0
  | .inl (t,.inr (.inr k)) =>
      if owner L t=b ∧ k=q.2.2 then xInt L D b t q.1*Y t q.2.1 else 0
  | .inr (t,u) =>
      if owner L t=b+1 ∧ owner L u=b+1 ∧ group L t=group L u then
        (xInt L D b t q.1-xInt L D b u q.1)*Y u q.2.1*Z t q.2.2
      else 0

theorem entry_withFactors (L : Layout) (D : ReducedData) (b : ℕ)
    (Y Z : Fin r → Fin m → ℤ) (q : Row m) (c : Col r m) :
    entry L (withFactors D Y Z).factors b q c = entryWith L D.factors b Y Z q c := by
  rcases c with ⟨t,i|j|k⟩|⟨t,u⟩
  · simp only [entry,entryWith,y_withFactors,z_withFactors]
  · simp only [entry,entryWith,z_withFactors]
  · simp only [entry,entryWith,y_withFactors]
  · simp only [entry,entryWith,y_withFactors,z_withFactors]

theorem normalized_iff (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (Y Z : Fin r → Fin m → ℤ) :
    normalized L (withFactors D Y Z) b r m hr ↔
      ∀ j : Fin m, j.val < D.own.size →
        owner L (ownAt D hr j)=b ∧ xInt L D.factors b (ownAt D hr j) 0=1 ∧
        ∀ l : Fin m, Y (ownAt D hr j) l=(if l=j then 1 else 0) ∧
          Z (ownAt D hr j) l=(if l=j then 1 else 0) := by
  unfold normalized
  rw [y_withFactors,z_withFactors]

theorem covers_iff (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m) (Y Z : Fin r → Fin m → ℤ) :
    covers L (withFactors D Y Z) b hr hm ↔ covers L D b hr hm := Iff.rfl

def fastMinor (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m) (Y Z : Fin r → Fin m → ℤ) :
    Matrix (Fin D.coords.size) (Fin D.coords.size) ℤ :=
  fun i j =>
    let q := coordAt D hm j
    let c := eqAt D hr i
    if q.2.1.val < D.own.size ∨ q.2.2.val < D.own.size then
      entryWith L D.factors b Y Z q c -
        cellSlope D.own.size (slope L D b hr) q.2.1 q.2.2 *
          entryWith L D.factors b Y Z (0,q.2.1,q.2.2) c
    else entryWith L D.factors b Y Z q c

theorem minor_eq (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m) (Y Z : Fin r → Fin m → ℤ) :
    EvenReducedCertificate.minor L (withFactors D Y Z) b hr hm =
      fastMinor L D b hr hm Y Z := by
  funext i j
  unfold EvenReducedCertificate.minor fastMinor reducedEntry
  simp only [entry_withFactors]

#print axioms valueAt_flat
#print axioms normalized_iff
#print axioms covers_iff
#print axioms minor_eq
end ResearchVerification.Friedland.SquareH2.ReducedCompactFactors
