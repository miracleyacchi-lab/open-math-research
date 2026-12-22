import X2ShortActualFullTable0711
import X2ShortPhysicalSecant1702
namespace RectangularH3.X2
noncomputable section
open Matrix MvPolynomial G29OneTarget
open scoped BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC

def shortSiteY0812 (R : Raw) (e : Fin r ≃ Σu,F u) (p : Fin r) :=
  (R.donor (e p).1).y (e p).2
def shortSiteZ0812 (R : Raw) (e : Fin r ≃ Σu,F u) (p : Fin r) :=
  (R.donor (e p).1).z (e p).2

def shortVel0812 (R : Raw) (outA outB : Fin a→Fin a) (η : ℂ)
    (u : Fin a) (h : F u) (k : Fin a) : ℂ :=
  (R.donor u).speed h * (Pi.single (outA u) (1:ℂ) : Fin a→ℂ) k +
    h.elim (fun _=>0) (fun _=>η⁻¹) * (Pi.single (outB u) (1:ℂ) : Fin a→ℂ) k

def shortTilt0812 (R : Raw) (next outA outB : Fin a→Fin a)
    (σ : ∀u,F u→ℂ) (η θ : ℂ) (u : Fin a) (h : F u) (k : Fin a) : ℂ :=
  σ u h * (Pi.single (next u) (1:ℂ) : Fin a→ℂ) k + θ * shortVel0812 R outA outB η u h k

def shortSiteX0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ)
    (η θ ρ : ℂ) (p : Fin r) (k : Fin a) : ℂ :=
  (Pi.single (e p).1 (1:ℂ) : Fin a→ℂ) k + η*θ*ρ*shortTilt0812 R next outA outB σ η θ (e p).1 (e p).2 k

/-- The entire compensated native column, with fixed η and original
y/z/labels. At θ=ρ=0 the correction genuinely vanishes. -/
def shortPhysicalColumn0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η θ ρ : ℂ)
    (g u : Fin a) (kind : Fin 3) (h : F u) (w : B u→ℂ) (v : F (next u)→ℂ) :
    TensorIndex a b c→ℂ :=
  let V := shortVel0812 R outA outB η u
  let J := (∑ l, w l • pureCyclic2258 (fun k=>(V (.inl l) k-V h k)/(σ u (.inl l)-σ u h))
      ((R.donor u).y (.inl l)) ((R.donor u).z h)) +
    (η*ρ) • (∑ l, v l • pureCyclic2258 (shortTilt0812 R next outA outB σ η θ (next u) l)
      ((R.donor (next u)).y l) ((R.donor u).z h))
  if kind=0 then pureCyclic2258 (Pi.single g 1) ((R.donor u).y h) ((R.donor u).z h)
  else if kind=1 then J else η • J

/-- Site-equivalence is the only point indexing; every actual compensated
column of the fixed menu lies in the original tangent range. -/
theorem short_physical_column_mem0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ)
    (η θ ρ : ℂ) (hη : η≠0) (hθ : θ≠0) (hρ : ρ≠0)
    (hσ : ∀u, Function.Injective (σ u))
    (g u : Fin a) (kind : Fin 3) (h : F u) (w : B u→ℂ) (v : F (next u)→ℂ)
    (hCancel : ∀ k, (∑ l,w l*(R.donor u).y (.inl l) k)+
      (∑ l,v l*(R.donor (next u)).y l k)=0) :
    shortPhysicalColumn0812 R next outA outB σ η θ ρ g u kind h w v ∈
      LinearMap.range (tangentMatrix (shortSiteX0812 R e next outA outB σ η θ ρ)
        (shortSiteY0812 R e) (shortSiteZ0812 R e)).mulVecLin := by
  classical
  let p : F u→Fin r := fun h=>e.symm ⟨u,h⟩
  let pn : F (next u)→Fin r := fun h=>e.symm ⟨next u,h⟩
  let x := shortSiteX0812 R e next outA outB σ η θ ρ
  let y := shortSiteY0812 R e
  let z := shortSiteZ0812 R e
  change _ ∈ LinearMap.range (tangentMatrix x y z).mulVecLin
  have hY (l : F u) : y (p l)=(R.donor u).y l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).y q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hZ (l : F u) : z (p l)=(R.donor u).z l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).z q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hYN (l : F (next u)) : y (pn l)=(R.donor (next u)).y l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).y q.2) (e.apply_symm_apply ⟨next u,l⟩)
  by_cases hk : kind=0
  · simpa [shortPhysicalColumn0812,hk,hY,hZ] using first_arm_mem2258 x y z (p h) (Pi.single g 1)
  let δ := η*θ*ρ
  have hδ : δ≠0 := mul_ne_zero (mul_ne_zero hη hθ) hρ
  have hX (l : F u) (k : Fin a) : x (p l) k = (Pi.single u (1:ℂ) : Fin a→ℂ) k + δ *
      (σ u l * (Pi.single (next u) (1:ℂ) : Fin a→ℂ) k + θ * ((R.donor u).speed l*(Pi.single (outA u) (1:ℂ) : Fin a→ℂ) k +
      l.elim (fun _=>0) (fun _=>η⁻¹)*(Pi.single (outB u) (1:ℂ) : Fin a→ℂ) k)) := by
    exact congrArg (fun q : Σu,F u => (Pi.single q.1 (1:ℂ) : Fin a→ℂ) k + δ * shortTilt0812 R next outA outB σ η θ q.1 q.2 k) (e.apply_symm_apply ⟨u,l⟩)
  have hXN (l : F (next u)) (k : Fin a) : x (pn l) k = (Pi.single (next u) (1:ℂ) : Fin a→ℂ) k +
      δ * shortTilt0812 R next outA outB σ η θ (next u) l k := by
    exact congrArg (fun q : Σu,F u => (Pi.single q.1 (1:ℂ) : Fin a→ℂ) k + δ * shortTilt0812 R next outA outB σ η θ q.1 q.2 k) (e.apply_symm_apply ⟨next u,l⟩)
  have hh := short_physical_secant1702 x y z p pn (σ u) (R.donor u).speed
    (Pi.single u 1) (Pi.single (next u) 1) (Pi.single (outA u) 1) (Pi.single (outB u) 1)
    (shortTilt0812 R next outA outB σ η θ (next u)) η θ δ hδ hθ (hσ u) h w v
    (fun k=>by simp only [hY,hYN]; exact hCancel k) hX hXN
  have hr : δ/θ=η*ρ := by dsimp [δ]; field_simp
  by_cases h1 : kind=1
  · simpa only [shortPhysicalColumn0812,if_neg hk,if_pos h1,shortVel0812,hY,hYN,hZ,hr] using hh.1
  · simpa only [shortPhysicalColumn0812,if_neg hk,if_neg h1,shortVel0812,hY,hYN,hZ,hr] using hh.2

#print axioms short_physical_column_mem0812
end
end RectangularH3.X2
