import FAV24SpecialCorrectionChart2039

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {I J K L : Type*} [Fintype J] [Fintype K] [Fintype L]

/-- Associativity of the actual column append, by actual coefficients
rather than a new choice of projected vectors. -/
theorem fromCols_assoc_surj2039 (A : Matrix I J ℂ) (B : Matrix I K ℂ) (C : Matrix I L ℂ)
    (fill : Function.Surjective ((A.fromCols B).fromCols C).mulVec) :
    Function.Surjective (A.fromCols (B.fromCols C)).mulVec := by
  intro x
  obtain ⟨v,hv⟩ := fill x
  let w : J⊕(K⊕L)→ℂ := Sum.elim (fun j=>v (.inl (.inl j)))
    (Sum.elim (fun k=>v (.inl (.inr k))) (fun l=>v (.inr l)))
  refine ⟨w,?_⟩
  rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec] at hv ⊢
  change A.mulVec (fun j=>v (.inl (.inl j)))+
      (B.mulVec (fun k=>v (.inl (.inr k)))+C.mulVec (fun l=>v (.inr l)))=x
  rw [←add_assoc]
  exact hv

variable {a b c r : ℕ} {Q P H S : Type*}
  [Fintype Q] [Fintype P] [Fintype S] [DecidableEq Q] [DecidableEq H]

/-- The actual V24 hybrid special construction, on one common chart.
The retained baseline minor witnesses and exact scalar class-leading
conditions are the only remaining special chart obligations; each
receiver has a literal hybrid seat plan, not a supplied rank.
The full actual B/W normalization is the original divided-column
cyclic perturbation, with special adjugate columns appended. -/
theorem grid_of_hybrid_special_chart2039
    (C : PhysicalChart2039 a b c r Q P H) (D : SpecialCorrectionChart2039 C S)
    {I : Fin a→Type*} (plans : ∀g,HybridReceiverPlan2039 C D.dest (C.l∘D.pair) (C.u∘D.pair) g (I g)) :
    GridSpan a b c r := by
  classical
  let p : S→MvPolynomial (hybridVar2039 r b c) ℂ := fun q=>
    retainedMinorPolynomial2039 C.owner C.next C.l C.u
      (C.next (C.owner (C.l (D.pair q)))) (D.retained q)
  have hp : ∀q,p q≠0 := fun q=>retainedMinorNonzero2039 C.owner C.next C.l C.u _ _ (D.retainedWitness q)
  obtain ⟨w,fill,nz⟩ := hybrid_common_open2039 C D.dest (C.l∘D.pair) (C.u∘D.pair) plans p hp
  let Y:=hybridY2039 w
  let Z:=hybridZ2039 w
  let scale (q:S) := D.sigma q*D.det Y Z q
  have hdet (q:S) : D.det Y Z q≠0 := by
    have he := retainedMinorRead2039 C.owner C.next C.l C.u
      (C.next (C.owner (C.l (D.pair q)))) (D.retained q) w
    change eval w (p q)=D.det Y Z q at he
    exact he ▸ nz q
  have hs (q:S) : scale q≠0 := mul_ne_zero (D.sigmaNZ q) (hdet q)
  have fillScaled := fromCols_scaledSpecial_surj2039 (C.mat Y Z)
    (specialSingletonMatrix2039 D.dest (C.l∘D.pair) (C.u∘D.pair) Y Z) scale hs fill
  let BN := cancelCoeff2039 (a:=a) (b:=b) C.evalMark (cofactorG2039 Y C.source C.basis C.src) Z
  let WN := cofactorW2039 Y C.source C.basis C.src C.q0 C.qs
  let BAll := BN.fromCols (D.coeff Y Z)
  let WAll := WN.fromCols (D.W Y Z)
  let AAll : P⊕S→ℕ := Sum.elim C.A D.A
  let TAll : P⊕S→ℕ := Sum.elim C.B D.B
  have normCancel := cofactorCyclicCancel2039 C.owner C.next C.l C.u C.same Y Z
    C.source C.evalMark C.basis C.src C.q0 C.qs C.hl0 C.hls C.hu0 C.hus C.nextOwner
    (packetSlope2039 C.G C.group C.center C.β 0) (packetVel2039 C.G C.α C.v 0)
  have specCancel := D.cancel Y Z
  have cancel : baseTangentFA2039 C.owner C.next (packetSlope2039 C.G C.group C.center C.β 0)
      (packetVel2039 C.G C.α C.v 0) Y Z*BAll+div0 C.owner C.next C.l C.u Y Z*WAll=0 := by
    ext i q
    rcases q with q|q
    · exact congrFun (congrFun normCancel i) q
    · exact congrFun (congrFun specCancel i) q
  have hSame : ∀q p,WAll q p≠0→C.l q≠C.u q→C.group (C.l q)=C.group (C.u q)→
      (C.α (C.l q)=C.α (C.u q) ∧ C.v (C.l q)=C.v (C.u q)) ∨
      AAll p+min (C.β (C.l q)) (C.β (C.u q))≤TAll p+min (C.α (C.l q)) (C.α (C.u q)) := by
    intro q p hw hne hg
    rcases p with p|p
    · exact Or.inr (C.sameOrder q p (cofactor_actual_support2039 Y C.source C.basis C.src C.q0 C.qs q p hw) hne hg)
    · exact D.sameOrder q p (D.W_potential Y Z q p hw) hne hg
  have hCross : ∀q p,WAll q p≠0→C.group (C.l q)≠C.group (C.u q)→
      AAll p<TAll p+C.G+min (C.α (C.l q)) (C.α (C.u q)) := by
    intro q p hw hg
    rcases p with p|p
    · exact C.crossOrder q p (cofactor_actual_support2039 Y C.source C.basis C.src C.q0 C.qs q p hw) hg
    · exact D.crossOrder q p (D.W_potential Y Z q p hw) hg
  have leadEq : packetLead2039 C.owner C.next C.l C.u C.group C.α C.β AAll TAll C.v Y Z WAll=
      (packetLead2039 C.owner C.next C.l C.u C.group C.α C.β C.A C.B C.v Y Z WN).fromCols
        (fun i q=>specialSingletonMatrix2039 D.dest (C.l∘D.pair) (C.u∘D.pair) Y Z i q*scale q) := by
    ext i q
    rcases q with q|q
    · rfl
    · exact congrFun (congrFun (D.specialLead Y Z) i) q
  apply grid_of_actual_zeroPair_kernel2039 C.owner C.next C.noFix C.l C.u C.same Y Z
    BAll WAll C.G C.hG C.group C.center C.centerInj C.α C.β AAll TAll C.v C.slopeDistinct cancel hSame hCross
  rw [leadEq,baselineZeroChart2039]
  exact fromCols_assoc_surj2039 _ _ _ fillScaled

#print axioms fromCols_assoc_surj2039
#print axioms grid_of_hybrid_special_chart2039
end
end RectangularH3.FA2039S
