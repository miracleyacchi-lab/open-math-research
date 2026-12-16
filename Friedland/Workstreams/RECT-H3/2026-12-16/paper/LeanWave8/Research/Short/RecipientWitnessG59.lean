import LowAnnihilatorG59
import JointRowsG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}

/-- At each low recipient, a genuine old B vector outside its incident
span can have nonzero value under the prescribed missing covector. The
tilt specialization has no other missing quotients when the deficit is
exactly a−1. -/
theorem recipient_witness {U V : Type*} [Fintype U] [Fintype V]
    (y : U → Vec b) (z : V → Vec c)
    (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z) (i k : Fin a)
    (hk : k ≠ i) (ha : 4 ≤ a)
    (hd : (b-Fintype.card U)+(c-Fintype.card V)=a-1)
    (ystar : Vec b) (hnew : ystar ∉ oldSpace y) :
    ∃ p : TiltPar a b c → ℂ,
      ∃ f : Resid b c U V → ℂ,
        Function.Injective ((hardMatrix y z hy hz i k).map (eval p)).mulVec ∧
        (∀ j, ∑ l, f l * eval p (hardMatrix y z hy hz i k l j) = 0) ∧
        (∑ l, f (.inl l) * qmap y hy ystar l) ≠ 0 := by
  classical
  have hn : qmap y hy ystar ≠ 0 := (qmap_zero_iff y hy ystar).not.mpr hnew
  have hex : ∃ l, qmap y hy ystar l ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨l,hl⟩ := hex
  let j₀ : Resid b c U V := .inl l
  let f : Resid b c U V → ℂ := fun j => if j=j₀ then 1 else 0
  have hE : Fintype.card (Diff i k) = Fintype.card {j // j ≠ j₀} := by
    have hL := Fintype.card_congr (diffLabel i k hk)
    simp only [Fintype.card_fin] at hL
    rw [← hL,Fintype.card_of_subtype (Finset.univ.erase j₀)]
    · simp [Finset.card_erase_of_mem (Finset.mem_univ j₀), Fintype.card_sum, hd]
      omega
    · intro j; simp
  let E := Fintype.equivOfCardEq hE
  have hf : f j₀ ≠ 0 := by simp [f]
  obtain ⟨p,hp,hann⟩ := low_covector_specialization y z hy hz i k f j₀ hf E
  refine ⟨p,f,hp,hann,?_⟩
  simpa [f,j₀,ite_mul] using hl
#print axioms recipient_witness
end
end RectangularH3.G59
