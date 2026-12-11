import ResearchVerification.Friedland.SquareH2.EvenReducedCertificate

namespace ResearchVerification.Friedland.SquareH2.EvenReducedUnits
open Matrix MvPolynomial GroupedPolynomialAssembly EvenLiteralCertificate EvenReducedCertificate
open scoped BigOperators Nat
variable {m r s : ℕ}

theorem annihilator_zero_unit (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m)
    (hN : normalized L D b r m hr) (hC : covers L D b hr hm)
    (hV : IsUnit ((EvenReducedCertificate.minor L D b hr hm).map (Int.castRingHom ℂ)))
    (F : Row m → ℂ)
    (hcol : ∀ c : Col r m,∑ q,F q*(entry L D.factors b q c:ℂ)=0) :
    F=0 := by
  classical
  have hcond := conditions_of_annihilator L D b hr hN F hcol
  let f (j : Fin D.coords.size) := F (coordAt D hm j)
  let M := (EvenReducedCertificate.minor L D b hr hm).map (Int.castRingHom ℂ)
  have hu : IsUnit M := hV
  have hf : M.mulVec f=0 := by
    funext i
    have H := transport_sum L D b hr hm hC F
      (fun q => (entry L D.factors b q (eqAt D hr i):ℂ)) hcond
    rw [hcol] at H
    change (∑ j : Fin D.coords.size,
      (reducedEntry L D b hr (coordAt D hm j) (eqAt D hr i):ℂ) *
        F (coordAt D hm j))=0
    simp_rw [cast_reduced]
    simpa only [mul_comm] using H.symm
  have hz : f=0 := (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hf.trans (Matrix.mulVec_zero _).symm)
  funext q
  have H := transport_sum L D b hr hm hC F (fun p => if p=q then 1 else 0) hcond
  have H0 (i : Fin D.coords.size) : F (coordAt D hm i)=0 := congrFun hz i
  simp only [H0,zero_mul,Finset.sum_const_zero] at H
  simpa [mul_ite] using H

/-- The same complex-valued local matrix in the common polynomial
space is surjective; the finite check was on its smaller conormal. -/
theorem local_surj_unit (L : Layout) (D : ReducedData) (b : Fin s) (hr : 0 < r) (hm : 0 < m)
    (hN : normalized L D b.val r m hr) (hC : covers L D b.val hr hm)
    (hV : IsUnit ((EvenReducedCertificate.minor L D b.val hr hm).map (Int.castRingHom ℂ))) :
    ∃ v : P (Fin (2*s)) (Fin m) (Fin m) (Fin r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
        (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map (eval v)).mulVec := by
  classical
  let M := (localMatrix (J:=Fin m) (C:=Fin m) (block (s:=s))
    (owner L) (group L) (fun t : Fin r => (scale L t:ℂ)) b.val).map
      (eval (valuation (s:=s) D.factors))
  let e := rowCell (m:=m) b
  have hind : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    let F : Row m → ℂ := c ∘ e
    have hcol (d : Col r m) : ∑ p,F p*(entry L D.factors b.val p d:ℂ)=0 := by
      have H : (∑ p : LocalCell (block (s:=s)) b.val (Fin m) (Fin m),c p*M p (embedCol b d))=0 := by
        simpa [Matrix.row] using congrFun hc (embedCol b d)
      calc
        _ = ∑ p : Row m,c (e p)*M (e p) (embedCol b d) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [entry_eq L D.factors b p d]
          rfl
        _ = _ := (e.sum_comp (fun p => c p*M p (embedCol b d))).trans H
    have hz := annihilator_zero_unit L D b.val hr hm hN hC hV F hcol
    obtain ⟨p,hp⟩ := e.surjective q
    simpa only [F,Function.comp_apply,hp,Pi.zero_apply] using congrFun hz p
  have hdim : Module.finrank ℂ (LinearMap.range M.mulVecLin)=
      Module.finrank ℂ (LocalCell (block (s:=s)) b.val (Fin m) (Fin m) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact hind.rank_matrix
  exact ⟨valuation D.factors,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hdim)⟩

theorem bounded_of_units (s m r : ℕ) (hr : 0 < r) (hm : 0 < m)
    (he : r=SquareWidthAnchors.expected (2*s) m)
    (L : Layout) (D : Fin s → ReducedData)
    (hN : ∀ b,normalized L (D b) b.val r m hr)
    (hC : ∀ b,covers L (D b) b.val hr hm)
    (hV : ∀ b,IsUnit ((EvenReducedCertificate.minor L (D b) b.val hr hm).map (Int.castRingHom ℂ))) :
    SquareWidthAnchors.BoundedSquare (2*s) m := by
  subst r
  apply GenericSquareGrowth.bounded_of_spans
  apply GroupedPolynomialAssembly.assemble s (block (s:=s)) (owner L) (group L)
    (fun t : Fin (SquareWidthAnchors.expected (2*s) m) => (scale L t:ℂ))
  · intro i
    unfold block
    have hi := i.isLt
    omega
  · intro b
    exact local_surj_unit L (D b) b hr hm (hN b) (hC b) (hV b)

#print axioms annihilator_zero_unit
#print axioms local_surj_unit
#print axioms bounded_of_units
end ResearchVerification.Friedland.SquareH2.EvenReducedUnits
