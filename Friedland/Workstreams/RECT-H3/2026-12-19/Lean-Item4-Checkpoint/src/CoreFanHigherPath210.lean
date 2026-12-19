import CoreFanHigherStep208
import CoreFanSpectrumOpen209

/-! The matrices tested by the common guard are the differences on
the actual branch path: at each position exactly one old target block
is replaced. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def higherPrefixMap210 {h : ℕ} (src dest : Fin h → V →ₗ[K] V) (s : ℕ) :
    V →ₗ[K] (Fin h → V) :=
  LinearMap.pi (fun j => if j.val<s then dest j else src j)

theorem higherPrefixMap_step210 {h : ℕ} (src dest : Fin h → V →ₗ[K] V) (j : Fin h) :
    higherPrefixMap210 src dest (j.val+1) - higherPrefixMap210 src dest j.val =
    (LinearMap.single K (fun _ => V) j).comp (dest j-src j) := by
  classical
  ext v i
  change (if i.val<j.val+1 then dest i else src i) v -
    (if i.val<j.val then dest i else src i) v =
    (Pi.single j ((dest j-src j) v) : Fin h → V) i
  by_cases he : i=j
  · subst i
    simp
  · have hv : i.val≠j.val := fun h => he (Fin.ext h)
    by_cases hi : i.val<j.val
    · have h' : i.val<j.val+1 := by omega
      simp [hi,h',he]
    · have h' : ¬i.val<j.val+1 := by omega
      simp [hi,h',he]

theorem higherPrefixMap_zero210 {h : ℕ} (src dest : Fin h → V →ₗ[K] V) :
    higherPrefixMap210 src dest 0 = LinearMap.pi src := by
  ext x i
  simp [higherPrefixMap210]

theorem higherPrefixMap_last210 {h : ℕ} (src dest : Fin h → V →ₗ[K] V) :
    higherPrefixMap210 src dest h = LinearMap.pi dest := by
  ext x i
  simp [higherPrefixMap210]

section Affine
variable {J : Type*} [Fintype J] [CharZero K] [Infinite K] {d : ℕ}

abbrev HigherEndpointIndex210 (J : Type*) (d : ℕ) := J × Fin (d+1) × Fin (d+1)

noncomputable def higherAffineChanges210
    (origin : J → Matrix (Fin (d+1)) (Fin (d+1)) K) :
    J → Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial (HigherEndpointIndex210 J d) K) :=
  fun j => Matrix.of (fun a b => MvPolynomial.X (j,a,b) - MvPolynomial.C (origin j a b))

theorem higherAffineChanges_common210
    (origin : J → Matrix (Fin (d+1)) (Fin (d+1)) K)
    (Q : MvPolynomial (HigherEndpointIndex210 J d) K) (hQ : Q ≠ 0) :
    ∃ pt : HigherEndpointIndex210 J d → K, MvPolynomial.eval pt Q ≠ 0 ∧
      ∀ j, let actual := Matrix.of (fun a b => pt (j,a,b)) - origin j
           let p := actual.charpoly
           ∃ u v : Polynomial K, u*p+v*p.derivative=1 := by
  classical
  let z : Fin (d+1) → K := fun i => i.val
  let seed : HigherEndpointIndex210 J d → K :=
    fun t => origin t.1 t.2.1 t.2.2 + Matrix.diagonal z t.2.1 t.2.2
  have hz : Function.Injective z := by
    intro i j hij
    apply Fin.ext
    change (i.val : K) = (j.val : K) at hij
    exact_mod_cast hij
  have hs (j : J) : (higherAffineChanges210 origin j).map (MvPolynomial.eval seed) =
      Matrix.diagonal z := by
    apply Matrix.ext
    intro i k
    simp [higherAffineChanges210,seed,add_sub_cancel_left]
  obtain ⟨pt,hpt,hall⟩ := higherCommonSpectrum209 (higherAffineChanges210 origin)
    (fun j => ⟨seed,z,hz,hs j⟩) Q hQ
  refine ⟨pt,hpt,fun j => ?_⟩
  have he : (higherAffineChanges210 origin j).map (MvPolynomial.eval pt) =
      Matrix.of (fun a b => pt (j,a,b)) - origin j := by
    apply Matrix.ext
    intro a b
    simp [higherAffineChanges210]
  simpa only [he] using hall j

end Affine
#print axioms higherPrefixMap_step210
#print axioms higherAffineChanges_common210
end RectangularH3.FortyEight.SmallWide
