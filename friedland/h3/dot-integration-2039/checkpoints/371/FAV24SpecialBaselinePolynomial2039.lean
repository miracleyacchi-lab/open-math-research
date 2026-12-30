import FAV24HybridCommonOpen2039
import FAV24SpecialBlockAdjugateV22039

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q : Type*} [Fintype Q]

abbrev ActualBaselineCols2039 a b c r Q := ArmIndex a b c r⊕Q

/-- Actual coordinate-owner zeroth-order baseline in a polynomial ring.
It is literally the original tangent columns plus true D0 columns. -/
def actualBaseline2039 {R : Type*} [CommRing R]
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    Matrix (TensorIndex a b c) (ActualBaselineCols2039 a b c r Q) R :=
  (tangentMatrix (physicalBaseX2039 owner) Y Z).fromCols
    (physicalBaseD2039 owner next l u Y Z)

def actualBaselineTag2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l : Q→Fin r) : ActualBaselineCols2039 a b c r Q→Fin a
  | .inl (_,.inl i) => i
  | .inl (t,.inr _) => owner t
  | .inr q => next (owner (l q))

theorem actualBaselineSupport2039 {R : Type*} [CommRing R]
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    ∀g j col,actualBaselineTag2039 (b:=b) (c:=c) owner next l col≠g→
      actualBaseline2039 owner next l u Y Z (g,j) col=0 := by
  classical
  intro g j col h
  rcases j with ⟨j,k⟩
  rcases col with col|q
  · rcases col with ⟨t,arm⟩
    rcases arm with arm|arm
    · have hn : arm≠g := h
      change tangentMatrix (physicalBaseX2039 owner) Y Z (g,j,k) (t,.inl arm)=0
      simp [tangentMatrix,hn]
    · have hn : g≠owner t := Ne.symm h
      rcases arm with z|z
      · change tangentMatrix (physicalBaseX2039 owner) Y Z (g,j,k) (t,.inr (.inl z))=0
        simp [tangentMatrix,physicalBaseX2039,hn]
      · change tangentMatrix (physicalBaseX2039 owner) Y Z (g,j,k) (t,.inr (.inr z))=0
        simp [tangentMatrix,physicalBaseX2039,hn]
  · have hn : g≠next (owner (l q)) := Ne.symm h
    change physicalBaseD2039 owner next l u Y Z (g,j,k) q=0
    simp [physicalBaseD2039,hn]

theorem actualBaselineMap2039 {R R' : Type*} [CommRing R] [CommRing R']
    (f : R→+*R') (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→R) (Z : Fin r→Fin c→R) :
    (actualBaseline2039 owner next l u Y Z).map f=
      actualBaseline2039 owner next l u (fun i j=>f (Y i j)) (fun i j=>f (Z i j)) := by
  classical
  have hx : (fun i j=>f (physicalBaseX2039 owner i j : R))=(physicalBaseX2039 owner : Fin r→Fin a→R') := by
    funext i j
    by_cases h:j=owner i <;> simp [physicalBaseX2039,h]
  have ht := tangentMatrix_map f (physicalBaseX2039 owner : Fin r→Fin a→R) Y Z
  rw [hx] at ht
  ext i col
  rcases col with col|q
  · exact congrFun (congrFun ht i) col
  · change f (physicalBaseD2039 owner next l u Y Z i q)=
      physicalBaseD2039 owner next l u (fun i j=>f (Y i j)) (fun i j=>f (Z i j)) i q
    by_cases h:i.1=next (owner (l q)) <;> simp [physicalBaseD2039,h]

/-- Exact zero-chart baseline equality for arbitrary actual centers/velocities. -/
theorem baselineZeroChart2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (s : Fin r→ℂ) (v : Fin r→Fin a→ℂ)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) :
    (baseTangentFA2039 owner next s v Y Z).fromCols (div0 owner next l u Y Z)=
      actualBaseline2039 owner next l u Y Z := by
  have hx : chartX owner next s v 0 0=physicalBaseX2039 owner := by
    funext i j
    by_cases h:j=owner i <;> simp [chartX,physicalBaseX2039,h]
  unfold baseTangentFA2039 actualBaseline2039
  rw [hx]
  rfl

/-- Polynomial retained minor, with the actual same original coordinate
columns e and one genuine receiver f. Its specialization is exactly
the determinant in the baseline adjugate relation. -/
def retainedMinorPolynomial2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (f : Fin a) (e : Fin b×Fin c↪ActualBaselineCols2039 a b c r Q) :
    MvPolynomial (hybridVar2039 r b c) ℂ :=
  (deletedMinor2039 (trueReceiverRows2039
    (actualBaseline2039 owner next l u (fun i j=>X (.inl (i,j))) (fun i j=>X (.inr (i,j)))) f) e).det

theorem retainedMinorRead2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (f : Fin a) (e : Fin b×Fin c↪ActualBaselineCols2039 a b c r Q)
    (w : hybridVar2039 r b c→ℂ) :
    eval w (retainedMinorPolynomial2039 owner next l u f e)=
      (deletedMinor2039 (trueReceiverRows2039
        (actualBaseline2039 owner next l u (hybridY2039 w) (hybridZ2039 w)) f) e).det := by
  classical
  let M := actualBaseline2039 owner next l u
    (fun i j=>X (.inl (i,j)) : Fin r→Fin b→MvPolynomial (hybridVar2039 r b c) ℂ)
    (fun i j=>X (.inr (i,j)))
  have hm : M.map (eval w)=actualBaseline2039 owner next l u (hybridY2039 w) (hybridZ2039 w) := by
    unfold M
    rw [actualBaselineMap2039]
    simp [hybridY2039,hybridZ2039]
  change eval w ((deletedMinor2039 (trueReceiverRows2039 M f) e).det)=_
  calc
    _ = ((deletedMinor2039 (trueReceiverRows2039 M f) e).map (eval w)).det := (eval w).map_det _
    _ = _ := by
      change (deletedMinor2039 (trueReceiverRows2039 (M.map (eval w)) f) e).det=_
      rw [hm]

/-- A genuine retained minor witness gives a nonzero polynomial,
not an assumption about an unprovided or abstract projected matrix. -/
theorem retainedMinorNonzero2039 (owner : Fin r→Fin a) (next : Fin a→Fin a)
    (l u : Q→Fin r) (f : Fin a) (e : Fin b×Fin c↪ActualBaselineCols2039 a b c r Q)
    (witness : ∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
      (deletedMinor2039 (trueReceiverRows2039 (actualBaseline2039 owner next l u Y Z) f) e).det≠0) :
    retainedMinorPolynomial2039 owner next l u f e≠0 := by
  obtain ⟨Y,Z,h⟩ := witness
  intro hn
  let w : hybridVar2039 r b c→ℂ := Sum.elim (fun z=>Y z.1 z.2) (fun z=>Z z.1 z.2)
  have he := retainedMinorRead2039 owner next l u f e w
  rw [hn,map_zero] at he
  exact h he.symm

#print axioms actualBaselineSupport2039
#print axioms actualBaselineMap2039
#print axioms baselineZeroChart2039
#print axioms retainedMinorRead2039
#print axioms retainedMinorNonzero2039
end
end RectangularH3.FA2039S
