import X2ShortPhysicalFamily0812
import X2ShortProjection0812
import X2ShortPhysicalSecantRow1741
import X2ShortPhysicalCorrection1741
namespace RectangularH3.X2
noncomputable section
open Matrix MvPolynomial G29OneTarget
open scoped TensorProduct BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC I J : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC

/-- Coordinate read of the exact compensated column, via the accepted
physical secant row at fixed η. Setting auxiliary ratio δ/θ=ηρ does
not modify the actual tangent membership proof. -/
theorem short_diff_projection0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η θ ρ : ℂ)
    (g u recv : Fin a) (h : F u) (w : B u→ℂ) (v : F (next u)→ℂ)
    (ij : I recv×J recv) :
    let D := {(R.donor u).project (P recv) (Z recv) with slope:=σ u}
    let A := (if recv=outA u then 1 else 0:ℂ) * primaryDifference0134 D h w ij
    let B' := (if recv=outB u then 1 else 0:ℂ) *
      (-(h.elim (fun _=>0) (fun _=>η⁻¹) *
        ∑l,w l*(σ u (.inl l)-σ u h)⁻¹*D.y (.inl l) ij.1)*D.z h ij.2)
    let Corr := (η*ρ) * ∑ l,v l *
      (shortTilt0812 R next outA outB σ η θ (next u) l recv *
        P recv ((R.donor (next u)).y l) ij.1 *
        Z recv ((R.donor u).z h) ij.2)
    shortProjection0812 P Z (shortPhysicalColumn0812 R next outA outB σ η θ ρ g u 1 h w v) ⟨recv,ij⟩
      = A+B'+Corr := by
  classical
  intro D A B' Corr
  let p : F u→Fin r := fun l=>e.symm ⟨u,l⟩
  let pn : F (next u)→Fin r := fun l=>e.symm ⟨next u,l⟩
  let y := shortSiteY0812 R e
  let z := shortSiteZ0812 R e
  have hY (l : F u) : y (p l)=(R.donor u).y l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).y q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hZ (l : F u) : z (p l)=(R.donor u).z l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).z q.2) (e.apply_symm_apply ⟨u,l⟩)
  have hYN (l : F (next u)) : y (pn l)=(R.donor (next u)).y l := by exact congrArg (fun q : Σu,F u => (R.donor q.1).y q.2) (e.apply_symm_apply ⟨next u,l⟩)
  have hh := short_physical_secant_row1741 recv (P recv) (Z recv) y z p pn
    (σ u) (R.donor u).speed (Pi.single (outA u) 1) (Pi.single (outB u) 1)
    (shortTilt0812 R next outA outB σ η θ (next u)) η 1 (η*ρ) h w v
  have hp := congrArg (fun x => shortPairCoordinates0812 (I recv) (J recv) x ij) hh
  simp only [div_one,hY,hZ,hYN] at hp
  change shortPairCoordinates0812 (I recv) (J recv)
    (quarticPhysicalRead0245 recv (P recv) (Z recv)
      (shortPhysicalColumn0812 R next outA outB σ η θ ρ g u 1 h w v)) ij = _
  simp only [shortPhysicalColumn0812,show (1:Fin 3)≠0 by decide,if_false,if_true,shortVel0812]
  rw [hp]
  rw [short_pair_coordinates_tmul0812]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Pi.single_apply,A,B',Corr,D,primaryDifference0134,LiteralDonor0134.project,
    Function.comp_apply,div_eq_mul_inv]
  have hC : (∑ l,v l * (shortTilt0812 R next outA outB σ η θ (next u) l recv *
        P recv ((R.donor (next u)).y l) ij.1 * Z recv ((R.donor u).z h) ij.2)) =
      (∑ l,v l * shortTilt0812 R next outA outB σ η θ (next u) l recv *
        P recv ((R.donor (next u)).y l) ij.1) * Z recv ((R.donor u).z h) ij.2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hC]
  ring

#print axioms short_diff_projection0812
end
end RectangularH3.X2
