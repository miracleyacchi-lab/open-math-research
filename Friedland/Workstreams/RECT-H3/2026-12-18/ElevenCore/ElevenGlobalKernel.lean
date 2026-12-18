import ElevenAssemblyKernels

namespace RectangularH3.ElevenCore

abbrev GlobalUnknown {I : Type*} (typ : I → Fin 5) :=
  Σ s : I, Σ t : I,
    Unknown (blockWidth (typ s)) (blockHeight (typ s)) (blockWidth (typ t))

abbrev GlobalRow {I : Type*} (typ : I → Fin 5) :=
  Σ s : I, Σ t : I,
    Row (blockWidth (typ s)) (blockHeight (typ s))
      (blockWidth (typ t)) (blockHeight (typ t))

/-- The blockwise operator on the actual dependent coefficient spaces. -/
noncomputable def globalBlockOperator {I : Type*} [DecidableEq I]
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (z : GlobalUnknown typ → ℂ) : GlobalRow typ → ℂ :=
  fun r =>
    (((parametricRows r.1 r.2.1
      (blockWidth (typ r.1)) (blockHeight (typ r.1))
      (blockWidth (typ r.2.1)) (blockHeight (typ r.2.1))).map
      (MvPolynomial.eval x)).mulVec
      (fun p => z ⟨r.1,r.2.1,p⟩)) r.2.2

theorem globalBlockOperator_kernel {I : Type*} [DecidableEq I]
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hl : ∀ s t (z : Unknown (blockWidth (typ s)) (blockHeight (typ s))
        (blockWidth (typ t)) → ℂ),
        ((parametricRows s t (blockWidth (typ s)) (blockHeight (typ s))
          (blockWidth (typ t)) (blockHeight (typ t))).map
          (MvPolynomial.eval x)).mulVec z = 0 → z = 0)
    (z : GlobalUnknown typ → ℂ)
    (hz : globalBlockOperator typ x z = 0) : z = 0 := by
  funext p
  rcases p with ⟨s,t,p⟩
  have hlocal : ((parametricRows s t (blockWidth (typ s))
      (blockHeight (typ s)) (blockWidth (typ t)) (blockHeight (typ t))).map
      (MvPolynomial.eval x)).mulVec (fun u => z ⟨s,t,u⟩) = 0 := by
    funext r
    exact congrFun hz ⟨s,t,r⟩
  exact congrFun (hl s t _ hlocal) p

theorem adjacent_global_kernel {I : Type*} [Fintype I] [DecidableEq I]
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      (∀ z : GlobalUnknown typ → ℂ,
        globalBlockOperator typ x z = 0 → z = 0) ∧
      (∀ s (i : Fin 6)
        (z : (Fin (8*blockWidth (typ s)-blockHeight (typ s)) ⊕
          Fin (blockWidth (typ s))) → ℂ),
        ((parametricRadial s (blockWidth (typ s)) (blockHeight (typ s))
          ⟨i.val, by omega⟩).map (MvPolynomial.eval x)).transpose.mulVec z = 0 →
        z = 0) := by
  obtain ⟨x,hl,hr⟩ := adjacent_assembly_kernels typ q ht
  exact ⟨x, globalBlockOperator_kernel typ x hl, hr⟩

#print axioms globalBlockOperator_kernel
#print axioms adjacent_global_kernel

end RectangularH3.ElevenCore
