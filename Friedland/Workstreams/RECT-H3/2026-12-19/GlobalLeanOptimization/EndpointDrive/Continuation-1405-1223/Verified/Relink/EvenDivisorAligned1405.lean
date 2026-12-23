import FourActualRootRoster1405
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial

/-- Original §6.159 exact-column case v=0. The same actual root
roster annihilates any interval of width at most q; no additional
row rank assumption. Works for all intervals at once. -/
theorem aligned_interval_test1405 {l q : ℕ} (hl:0<l) (hq:0<q) :
    ∃ (t:Fin (q*l)→ℂ) (ζ:Fin (q*l)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ f:Fin l→ℂ[X],
      (∀i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
      (∀j,f j=0∨(f j).natDegree<q) → f=0 := by
  obtain ⟨β,t,ζ,_hβ,hti,ht0,hζ,hinterp⟩:=actual_root_roster1405 (v:=0) hq hl
  let e:Fin (q*l) ≃ Fin (q*l+0):=finCongr (by simp)
  refine ⟨t∘e,ζ∘e,hti.comp e.injective,fun i=>ht0 (e i),fun i=>hζ (e i),?_⟩
  intro f htest hf
  have hc : ∀ i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0 := by
    intro i
    obtain ⟨a,rfl⟩:=e.surjective i
    exact htest a
  obtain ⟨g,hg,hdeg⟩:=hinterp f q hc hf
  have hz (j : Fin l) : g j=0 := by
    by_contra h
    have hd:=hdeg j h
    have hh : carryDegrees1338 l q 0 j=q := by
      simp [carryDegrees1338,j.isLt]
    rw [hh] at hd
    omega
  have hg0 : g=0 := funext hz
  rw [hg0,Matrix.mulVec_zero] at hg
  exact hg.symm
#print axioms aligned_interval_test1405
end RectangularH3.Four.V24
