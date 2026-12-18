import SplitCyclicGates165
import SplitProjectedGate160
import SplitReadback158

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
noncomputable section

variable {a b r : ℕ} {M : Fin a → ℕ}

abbrev MidFrames (b : ℕ) (M : Fin a → ℕ) :=
  ∀ g, Fin (M g) ⊕ Fin (b-M g) ≃ Fin b

abbrev MidPick (b : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a)) (g : Fin a) :=
  Fin (b-M (next g)) ↪ Fin (M g)

abbrev MidGateIndex (b : ℕ) (M : Fin a → ℕ) (next : Equiv.Perm (Fin a)) :=
  Fin a ⊕ (Σ g : Fin a, MidPick b M next g)

def middleRaw (p : RawVar r b → ℂ) : ListOf r b := fun i j => p (i,j)

def middlePoly (R : (Σ g, Fin (M g)) ≃ Fin r) (F : MidFrames b M) (g : Fin a) :
    Matrix (Fin b) (Fin (b-M g)) (MvPolynomial (RawVar r b) ℂ) :=
  polyHead (F g) (markRows (lab R g))

def middleChart (R : (Σ g, Fin (M g)) ≃ Fin r) (F : MidFrames b M)
    (p : RawVar r b → ℂ) (g : Fin a) : Matrix (Fin b) (Fin (b-M g)) ℂ :=
  (middlePoly R F g).map (eval p)

def middleChartFactor (R : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (F : MidFrames b M) : MidGateIndex b M next → MvPolynomial (RawVar r b) ℂ
  | .inl g => (markedPivot (lab R g) (inPart (F g))).det
  | .inr ⟨g,j⟩ => (markRows (j.trans (lab R g)) * middlePoly R F (next g)).det

theorem middle_chart_factor_ne (R : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (nf : ∀ g, next g≠g) (F : MidFrames b M)
    (j : MidGateIndex b M next) : middleChartFactor R next F j≠0 := by
  rcases j with g|⟨g,j⟩
  · exact markedPivot_nonzero _ _
  · apply projected_gate_nonzero (b:=b)
    intro u v he
    apply nf g
    exact congrArg Sigma.fst (R.injective he)

/-- One nonzero symbolic guard keeps every owner head and every
specified incoming pivot on the same raw middle variables. -/
theorem middle_chart_gate (R : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (nf : ∀ g, next g≠g) (F : MidFrames b M) :
    ∃ den : MvPolynomial (RawVar r b) ℂ, den≠0 ∧ ∀ p, eval p den≠0 →
      (∀ g, QuotientSplit (labels (middleRaw p) (lab R g)) (middleChart R F p g)) ∧
      (∀ g (j : MidPick b M next g),
        (((labels (middleRaw p) (lab R g))*middleChart R F p (next g)).submatrix j id).det≠0) := by
  classical
  let _ : Fintype (MidGateIndex b M next) := Fintype.ofFinite _
  let Q := middleChartFactor R next F
  refine ⟨gateProduct Q,gateProduct_ne_zero _ (middle_chart_factor_ne R next nf F),?_⟩
  intro p hp
  have ev (g : Fin a) : (markRows (b:=b) (lab R g)).map (eval p)=labels (middleRaw p) (lab R g) := by
    funext i j
    change eval p (rawPoly (lab R g i) j) = p (lab R g i,j)
    simp only [rawPoly,eval_X]
  constructor
  · intro g
    have hz := eval_gateProduct_ne Q p hp (.inl g)
    have he : eval p (markedPivot (lab R g) (inPart (F g))).det≠0 := hz
    have hsplit := eval_polyHead_split p (F g) (markRows (lab R g)) he
    simpa only [ev,middleChart,middlePoly] using hsplit
  · intro g j
    have hz := eval_gateProduct_ne Q p hp (.inr ⟨g,j⟩)
    have he : eval p (markRows (j.trans (lab R g)) * middlePoly R F (next g)).det≠0 := hz
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul] at he
    have hs : (markRows (b:=b) (j.trans (lab R g))).map (eval p) * middleChart R F p (next g) =
        ((labels (middleRaw p) (lab R g))*middleChart R F p (next g)).submatrix j id := by
      funext l k
      change (∑ i, eval p (rawPoly (lab R g (j l)) i)*middleChart R F p (next g) i k)=_
      simp only [rawPoly,eval_X]
      rfl
    rwa [← hs]

#print axioms middle_chart_gate
end
end RectangularH3.SmallWide.Paired186
