import SplitCyclicGates165
import SplitPilotNested2527_164

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split164.Pilot2527
noncomputable section

abbrev Frames := ∀ g : Fin 15, Fin (m g) ⊕ Fin (66-m g) ≃ Fin 66

def defaultFrame (g : Fin 15) : Fin (m g) ⊕ Fin (66-m g) ≃ Fin 66 :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (show m g≤66 by fin_cases g <;> decide)))

def frames (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : RecFrame) : Frames := fun g =>
  if h : g=0 then h.symm ▸ E₂
  else if h : g=13 then h.symm ▸ succFrame E₂
  else if h : g=14 then h.symm ▸ E₁ else defaultFrame g

theorem frames0 (A : Fin 40 ⊕ Fin 26 ≃ Fin 66) (B : RecFrame) : frames A B 0=B := by
  rw [frames,dif_pos rfl]
theorem frames13 (A : Fin 40 ⊕ Fin 26 ≃ Fin 66) (B : RecFrame) : frames A B 13=succFrame B := by
  rw [frames,dif_neg (by decide),dif_pos rfl]
theorem frames14 (A : Fin 40 ⊕ Fin 26 ≃ Fin 66) (B : RecFrame) : frames A B 14=A := by
  rw [frames,dif_neg (by decide),dif_neg (by decide),dif_pos rfl]

abbrev Params := RawVar 593 66
abbrev Poly := MvPolynomial Params ℂ
abbrev Pick (i : Fin 15) := Fin (66-m (next i)) ↪ Fin (m i)
abbrev GateIndex := Fin 15 ⊕ (Σ i : Fin 15, Pick i)

def Hp (F : Frames) (g : Fin 15) : Matrix (Fin 66) (Fin (66-m g)) Poly :=
  polyHead (b:=66) (F g) (markRows (lab roster g))
def midRaw (p : Params → ℂ) : ListOf 593 66 := fun i j => p (i,j)
def Hc (F : Frames) (p : Params → ℂ) (g : Fin 15) : Matrix (Fin 66) (Fin (66-m g)) ℂ :=
  (Hp F g).map (eval p)

def chartFactor (F : Frames) : GateIndex → Poly
  | .inl g => (markedPivot (lab roster g) (inPart (F g))).det
  | .inr ⟨i,j⟩ => (markRows (j.trans (lab roster i)) * Hp F (next i)).det

theorem chartFactor_ne (F : Frames) (a : GateIndex) : chartFactor F a≠0 := by
  rcases a with g|⟨i,j⟩
  · exact markedPivot_nonzero _ _
  · apply projected_gate_nonzero (b:=66)
    intro u v he
    apply noFixed i
    exact congrArg Sigma.fst (roster.injective he)

/-- Symbolic simultaneous full spark, not an enumeration or evaluation
of the exponentially many complementary matrices. -/
theorem full_chart_gate (F : Frames) :
    ∃ den : Poly, den ≠ 0 ∧ ∀ p, eval p den≠0 →
      (∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc F p g)) ∧
      (∀ i (j : Pick i),
        (((labels (midRaw p) (lab roster i))*Hc F p (next i)).submatrix j id).det≠0) := by
  classical
  let _ : Fintype GateIndex := Fintype.ofFinite _
  refine ⟨gateProduct (chartFactor F),gateProduct_ne_zero _ (chartFactor_ne F),?_⟩
  intro p hp
  have ev (g : Fin 15) : (markRows (b:=66) (lab roster g)).map (eval p)=labels (midRaw p) (lab roster g) := by
    ext i j
    change eval p (rawPoly (lab roster g i) j) = p (lab roster g i,j)
    simp only [rawPoly,eval_X]
  constructor
  · intro g
    have hz := eval_gateProduct_ne (chartFactor F) p hp (.inl g)
    have he : eval p (markedPivot (lab roster g) (inPart (F g))).det≠0 := hz
    have hsplit := eval_polyHead_split p (F g) (markRows (lab roster g)) he
    simpa only [ev,Hc,Hp] using hsplit
  · intro i j
    have hz := eval_gateProduct_ne (chartFactor F) p hp (.inr ⟨i,j⟩)
    have he : eval p (markRows (j.trans (lab roster i)) * Hp F (next i)).det≠0 := hz
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul] at he
    have hsub : (markRows (b:=66) (j.trans (lab roster i))).map (eval p) * Hc F p (next i) =
        ((labels (midRaw p) (lab roster i))*Hc F p (next i)).submatrix j id := by
      ext l k
      change (∑ a, eval p (rawPoly (lab roster i (j l)) a)*Hc F p (next i) a k)=_
      simp only [rawPoly,eval_X]
      rfl
    rwa [← hsub]

#print axioms full_chart_gate
end
end RectangularH3.SmallWide.Split165
