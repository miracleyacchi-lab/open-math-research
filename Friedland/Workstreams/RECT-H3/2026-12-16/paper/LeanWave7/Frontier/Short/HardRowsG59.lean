import HardQuotG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}

abbrev TiltPar (a b c : ℕ) := Fin a × (Fin b ⊕ Fin c)
abbrev Diff (i k : Fin a) := {j : Fin a // j ≠ i ∧ j ≠ k}
def tiltU (p : TiltPar a b c → ℂ) (j : Fin a) (l : Fin b) := p (j,.inl l)
def tiltV (p : TiltPar a b c → ℂ) (j : Fin a) (l : Fin c) := p (j,.inr l)
def dd {W : Type*} [AddCommGroup W] [Module ℂ W]
    (u : Fin a → W) (i j k : Fin a) : W :=
  (slope j-slope i)⁻¹ • (u j-u i) - (slope k-slope i)⁻¹ • (u k-u i)

def ddPoly (i j k : Fin a) (l : Fin b ⊕ Fin c) : MvPolynomial (TiltPar a b c) ℂ :=
  C ((slope j-slope i)⁻¹) * (X (j,l)-X (i,l)) -
  C ((slope k-slope i)⁻¹) * (X (k,l)-X (i,l))

theorem ddPoly_U (p : TiltPar a b c → ℂ) (i j k : Fin a) (l : Fin b) :
    eval p (ddPoly i j k (.inl l)) = dd (tiltU p) i j k l := by
  simp [ddPoly,dd,tiltU]
theorem ddPoly_V (p : TiltPar a b c → ℂ) (i j k : Fin a) (l : Fin c) :
    eval p (ddPoly i j k (.inr l)) = dd (tiltV p) i j k l := by
  simp [ddPoly,dd,tiltV]

def hardMatrix {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (i k : Fin a) :
    Matrix (Fin (b-Fintype.card I) ⊕ Fin (c-Fintype.card J)) (Diff i k)
      (MvPolynomial (TiltPar a b c) ℂ) :=
  fun t j => match t with
  | .inl ℓ => ∑ s : Fin b, C (qmap y hy (Pi.single s 1) ℓ) * ddPoly i j.val k (.inl s)
  | .inr ℓ => ∑ s : Fin c, C (qmap z hz (Pi.single s 1) ℓ) * ddPoly i j.val k (.inr s)

theorem qmap_coord {n m : ℕ} (M : Vec n →ₗ[ℂ] Vec m) (x : Vec n) (k : Fin m) :
    (∑ s, M (Pi.single s 1) k * x s) = M x k := by
  have h₀ : (∑ s : Fin n, x s • Pi.single s (1:ℂ)) = x := by
    funext j
    simp [Pi.single_apply,mul_ite]
  calc
    _ = M (∑ s : Fin n, x s • Pi.single s (1:ℂ)) k := by
      simp [map_sum,mul_comm]
    _ = _ := by rw [h₀]

theorem hardMatrix_eval {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (p : TiltPar a b c → ℂ) (i k : Fin a) (j : Diff i k) :
    ∀ t, eval p (hardMatrix y z hy hz i k t j) =
      t.elim (qmap y hy (dd (tiltU p) i j.val k))
        (qmap z hz (dd (tiltV p) i j.val k)) := by
  intro t
  cases t with
  | inl l =>
    simp only [hardMatrix,Sum.elim_inl,map_sum,map_mul,eval_C,ddPoly_U]
    exact qmap_coord _ _ _
  | inr l =>
    simp only [hardMatrix,Sum.elim_inr,map_sum,map_mul,eval_C,ddPoly_V]
    exact qmap_coord _ _ _

/-- Full variation in a fixed row is variation onto the actual quotient,
not onto an abstract space of the same dimension. -/
theorem hardMatrix_any {I J : Type*} [Fintype I] [Fintype J]
    (y : I → Vec b) (z : J → Vec c) (hy : LinearIndependent ℂ y) (hz : LinearIndependent ℂ z)
    (i k : Fin a)
    (M : Matrix (Fin (b-Fintype.card I) ⊕ Fin (c-Fintype.card J)) (Diff i k) ℂ) :
    ∃ p : TiltPar a b c → ℂ, (hardMatrix y z hy hz i k).map (eval p) = M := by
  classical
  choose U hU using fun j : Diff i k => qmap_surj y hy (fun t => M (.inl t) j)
  choose V hV using fun j : Diff i k => qmap_surj z hz (fun t => M (.inr t) j)
  let F (j : Fin a) : Vec b := if h : j ≠ i ∧ j ≠ k then U ⟨j,h⟩ else 0
  let G (j : Fin a) : Vec c := if h : j ≠ i ∧ j ≠ k then V ⟨j,h⟩ else 0
  obtain ⟨u,v,hu,hv⟩ := arbitrary_tilt i k F G
  let p : TiltPar a b c → ℂ := fun (j,l) => l.elim (u j) (v j)
  refine ⟨p,?_⟩
  ext t j
  simp only [Matrix.map_apply,hardMatrix_eval]
  have eU : dd (tiltU p) i j.val k = U j := by
    funext l
    have h := hu j.val j.property.1 j.property.2 l
    simpa [dd,tiltU,p,F,j.property,div_eq_mul_inv,mul_comm] using h
  have eV : dd (tiltV p) i j.val k = V j := by
    funext l
    have h := hv j.val j.property.1 j.property.2 l
    simpa [dd,tiltV,p,G,j.property,div_eq_mul_inv,mul_comm] using h
  rw [eU,eV,hU,hV]
  cases t <;> rfl
#print axioms hardMatrix_any
end
end RectangularH3.G59
