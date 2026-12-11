import ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralUnits
open Matrix MvPolynomial GroupedPolynomialAssembly EvenLiteralCertificate
open scoped BigOperators Nat
variable {s r m : ℕ}

theorem local_surj_unit (L : Layout) (D : Data) (b : Fin s) (hr : 0<r)
    (h : IsUnit ((minor (m:=m) L D b.val hr).map (Int.castRingHom ℂ))) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
        (owner L) (group L) (fun t : Fin r => (scale L t : ℂ)) b.val).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
    (owner L) (group L) (fun t : Fin r => (scale L t : ℂ)) b.val).map (eval (valuation D))
  let e := (rowCode m).symm.trans (rowCell (m:=m) b)
  let c (j : Fin (2*(m*m))) : EqCol (Fin (2*s)) (Fin m) (Fin m) (Fin r) :=
    embedCol b (colAt D hr j)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr h
  refine ⟨valuation D,?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin (2*(m*m)),if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  change M.mulVec (fun d => ∑ j : Fin (2*(m*m)),if c j=d then v j else 0) (e i)=T (e i)
  rw [TensorBorderGlue.mulVec_column_extension]
  have he (j : Fin (2*(m*m))) : M (e i) (c j)=
      (minor (m:=m) L D b.val hr i j : ℂ) :=
    (entry_eq L D b ((rowCode m).symm i) (colAt D hr j)).symm
  simp_rw [he]
  exact congrFun hv i

/-- All local certificates for one fixed group layout give the original
bounded integer witness. Independent local specializations are combined
by the existing common-polynomial theorem. -/
theorem bounded_of_units (s m r : ℕ) (hr : 0<r)
    (he : r=SquareWidthAnchors.expected (2*s) m)
    (L : Layout) (D : Fin s → Data)
    (h : ∀ b,IsUnit ((minor (m:=m) L (D b) b.val hr).map (Int.castRingHom ℂ))) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  subst r
  apply GenericSquareGrowth.bounded_of_spans
  apply GroupedPolynomialAssembly.assemble s (block (s:=s)) (owner L) (group L)
    (fun t : Fin (SquareWidthAnchors.expected (2*s) m) => (scale L t : ℂ))
  · intro i
    unfold block
    have hi := i.isLt
    omega
  · intro b
    exact local_surj_unit L (D b) b hr (h b)

#print axioms local_surj_unit
#print axioms bounded_of_units
end ResearchVerification.Friedland.SquareH2.EvenLiteralUnits
