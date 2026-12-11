import ResearchVerification.Friedland.SquareH2.TripleGroupedDetector
import ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate
import ResearchVerification.Friedland.SquareH2.SatelliteOrderedPrefixAssembly
import ResearchVerification.Friedland.TensorBorderDuality

/-! From the actual overmarked triple tangent matrix to its residual
kernel and then to the outgoing groups. The remaining overmark
rank-witness hypothesis is explicit; this is not a postulate of the
triple corank theorem. The normalized first m marks and the extra
marks belong to the very same partial matrix. -/

namespace ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly

open Matrix MvPolynomial GroupedCollisionGlue TripleOwnConormal
open TripleMinrankOpen
open scoped BigOperators Classical

abbrev Arm (m : ℕ) := Fin 3 ⊕ (Fin m ⊕ Fin m)
abbrev Marks (m d : ℕ) := Fin m ⊕ Fin d
abbrev Col (m d E : ℕ) := (Marks m d × Arm m) ⊕ (Fin E × Fin 3)
abbrev Param (m d E : ℕ) := (Fin d × Arm m) ⊕ Points m E

variable {m d E : ℕ}

/-- The normalized m own points plus d arbitrary additional own
points, and E external radial pairs. Only the latter two families
are variables here. -/
noncomputable def ownX (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Marks m d → Fin 3 → ℂ
  | .inl i => head s t i
  | .inr j => fun l => u (.inl (j,.inl l))

noncomputable def ownY (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inl l)))

noncomputable def ownZ (u : Param m d E → ℂ) : Marks m d → Fin m → ℂ
  | .inl i => EvenBorderWitness.unit i
  | .inr j => fun l => u (.inl (j,.inr (.inr l)))

def ext (u : Param m d E → ℂ) : Points m E → ℂ := u ∘ Sum.inr

/-- The complete literal partial tangent, with no outgoing points
included in this matrix. -/
noncomputable def «partial» (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    Matrix ((Fin 3 × Fin m × Fin m)) (Col m d E) ℂ := by
  classical
  exact fun q c => match c with
    | .inl c => tangent (ownX s t u) (ownY u) (ownZ u) q c
    | .inr (r,l) => if l=q.1 then ext u (r,.inl q.2.1)*ext u (r,.inr q.2.2) else 0


/-- Exact polynomial family for the same partial tangent. -/
noncomputable def poly (s t : Fin m → ℂ) :
    Matrix (Fin 3 × Fin m × Fin m) (Col m d E)
      (MvPolynomial (Param m d E) ℂ) := by
  classical
  let x : Marks m d → Fin 3 → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (head s t i l)
    | .inr j => fun l => X (.inl (j,.inl l))
  let y : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inl l)))
  let z : Marks m d → Fin m → MvPolynomial (Param m d E) ℂ :=
    fun p => match p with
    | .inl i => fun l => C (EvenBorderWitness.unit i l : ℂ)
    | .inr j => fun l => X (.inl (j,.inr (.inr l)))
  exact fun q c => match c with
  | .inl (p,.inl l) => if l=q.1 then y p q.2.1*z p q.2.2 else 0
  | .inl (p,.inr (.inl j)) => if j=q.2.1 then x p q.1*z p q.2.2 else 0
  | .inl (p,.inr (.inr k)) => if k=q.2.2 then x p q.1*y p q.2.1 else 0
  | .inr (r,l) => if l=q.1 then X (.inr (r,.inl q.2.1))*X (.inr (r,.inr q.2.2)) else 0

theorem eval_poly (s t : Fin m → ℂ) (u : Param m d E → ℂ) :
    (poly s t).map (eval u)=«partial» s t u := by
  classical
  ext q c
  change eval u (poly s t q c)=«partial» s t u q c
  rcases c with ⟨p,l|j|k⟩|⟨r,l⟩
  · cases p <;> by_cases h : l=q.1 <;>
      simp [poly,«partial»,tangent,ownY,ownZ,h]
  · cases p <;> by_cases h : j=q.2.1 <;>
      simp [poly,«partial»,tangent,ownX,ownZ,h]
  · cases p <;> by_cases h : k=q.2.2 <;>
      simp [poly,«partial»,tangent,ownX,ownY,h]
  · by_cases h : l=q.1 <;> simp [poly,«partial»,ext,h]

#print axioms eval_poly

end ResearchVerification.Friedland.SquareH2.TripleKernelGroupAssembly
