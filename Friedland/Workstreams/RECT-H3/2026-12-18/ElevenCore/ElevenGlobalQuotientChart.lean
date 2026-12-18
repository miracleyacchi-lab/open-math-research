import ElevenGlobalAdaptedFrames

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A V : I → Type*}
  [∀ s, AddCommGroup (A s)] [∀ s, Module ℂ (A s)]
  [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

def blockQuotientMap (f : ∀ s, A s →ₗ[ℂ] V s) :
    (∀ s, V s) →ₗ[ℂ] (∀ s, V s ⧸ (f s).range) :=
  diagonalFrame (fun s => (f s).range.mkQ)

theorem blockQuotientMap_surjective (f : ∀ s, A s →ₗ[ℂ] V s) :
    Function.Surjective (blockQuotientMap f) := by
  classical
  intro z
  choose v hv using fun s => Submodule.mkQ_surjective (f s).range (z s)
  exact ⟨v,funext hv⟩

theorem blockQuotientMap_ker (f : ∀ s, A s →ₗ[ℂ] V s) :
    (blockQuotientMap f).ker = (diagonalFrame f).range := by
  ext v
  rw [LinearMap.mem_ker, diagonalFrame_range]
  constructor
  · intro h s
    exact Submodule.Quotient.mk_eq_zero.mp (congrFun h s)
  · intro h
    funext s
    exact Submodule.Quotient.mk_eq_zero.mpr (h s)

noncomputable def globalMarkedQuotientEquiv (f : ∀ s, A s →ₗ[ℂ] V s) :
    ((∀ s, V s) ⧸ (diagonalFrame f).range) ≃ₗ[ℂ]
      (∀ s, V s ⧸ (f s).range) :=
  (Submodule.quotEquivOfEq (blockQuotientMap_ker f).symm).trans
    ((blockQuotientMap f).quotKerEquivOfSurjective
      (blockQuotientMap_surjective f))

theorem globalMarkedQuotientEquiv_mk (f : ∀ s, A s →ₗ[ℂ] V s)
    (v : ∀ s, V s) :
    globalMarkedQuotientEquiv f ((diagonalFrame f).range.mkQ v) =
      fun s => (f s).range.mkQ (v s) := by
  simp [globalMarkedQuotientEquiv, blockQuotientMap, diagonalFrame]

#print axioms globalMarkedQuotientEquiv
#print axioms globalMarkedQuotientEquiv_mk
end RectangularH3.ElevenCore
