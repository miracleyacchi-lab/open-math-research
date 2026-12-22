import X2ShortTopFamily0812
namespace RectangularH3.X2
noncomputable section
open Matrix MvPolynomial G29OneTarget
open scoped BigOperators
variable {a b c : ℕ}
variable {B Q T W WP WC : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC
local notation "Top" => ShortTopMark0812 B Q T b c
local notation "Poly" => MvPolynomial (Fin 2) ℂ

/-- Fixed-η polynomial matrix: all θ,ρ occur only in numerator factors.
The denominators belong to the already restored σ, and are constants. -/
def shortResidualPoly0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η : ℂ)
    (g u : Fin a) (kind : Fin 3) (h : F u) (w : B u→ℂ) (v : F (next u)→ℂ)
    (p : TensorIndex a b c) : Poly :=
  let V := shortVel0812 R outA outB η u
  let D : Poly := C (∑ l,w l*((V (.inl l) p.1-V h p.1)/(σ u (.inl l)-σ u h)) *
    (R.donor u).y (.inl l) p.2.1 * (R.donor u).z h p.2.2)
  let N : Poly := C η * X 1 * ∑ l : F (next u),
    C (v l * (R.donor (next u)).y l p.2.1 * (R.donor u).z h p.2.2) *
    (C (σ (next u) l * (Pi.single (next (next u)) (1:ℂ) : Fin a→ℂ) p.1)+
      X 0*C (shortVel0812 R outA outB η (next u) l p.1))
  if kind=0 then C (pureCyclic2258 (Pi.single g 1) ((R.donor u).y h) ((R.donor u).z h) p)
  else if kind=1 then D+N else C η*(D+N)

theorem short_residual_poly_read0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η : ℂ)
    (g u : Fin a) (kind : Fin 3) (h : F u) (w : B u→ℂ) (v : F (next u)→ℂ)
    (t : Fin 2→ℂ) (p : TensorIndex a b c) :
    eval t (shortResidualPoly0812 R next outA outB σ η g u kind h w v p) =
      shortPhysicalColumn0812 R next outA outB σ η (t 0) (t 1) g u kind h w v p := by
  classical
  by_cases h0 : kind=0
  · simp [shortResidualPoly0812,shortPhysicalColumn0812,h0]
  · by_cases h1 : kind=1
    · simp only [shortResidualPoly0812,shortPhysicalColumn0812,h1,show (1:Fin 3)≠0 by decide,if_false,if_true,map_add,map_mul,
        eval_C,eval_X,map_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        pureCyclic2258,shortTilt0812]
      congr 1
      · apply Finset.sum_congr rfl
        intro l _
        ring
      · congr 1
        apply Finset.sum_congr rfl
        intro l _
        ring
    · simp only [shortResidualPoly0812,shortPhysicalColumn0812,h0,h1,if_false,map_add,map_mul,
        eval_C,eval_X,map_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        pureCyclic2258,shortTilt0812]
      congr 1
      congr 1
      · apply Finset.sum_congr rfl
        intro l _
        ring
      · congr 1
        apply Finset.sum_congr rfl
        intro l _
        ring

def shortTopPoly0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η : ℂ)
    (m : Top) (p : TensorIndex a b c) : Poly :=
  let u := m.1
  let x (l : F u) : Poly := C ((Pi.single u (1:ℂ) : Fin a→ℂ) p.1) + C η * X 0 * X 1 *
    (C (σ u l*(Pi.single (next u) (1:ℂ) : Fin a→ℂ) p.1) + X 0*C (shortVel0812 R outA outB η u l p.1))
  let V := shortVel0812 R outA outB η u
  m.2.elim
    (fun q=> x q.1 * C ((R.donor u).y q.1 p.2.1 * (Pi.single q.2 (1:ℂ) : Fin c→ℂ) p.2.2))
    (Sum.elim
      (fun q=>x q.2 * C ((Pi.single q.1 (1:ℂ) : Fin b→ℂ) p.2.1 * (R.donor u).z q.2 p.2.2))
      (fun q=>(C ((Pi.single (next u) (1:ℂ) : Fin a→ℂ) p.1) +
        X 0*C ((V q.1 p.1-V q.2 p.1)/(σ u q.1-σ u q.2))) *
        C ((R.donor u).y q.1 p.2.1*(R.donor u).z q.2 p.2.2)))

omit [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)] in
theorem short_top_poly_read0812 (R : Raw)
    (next outA outB : Fin a→Fin a) (σ : ∀u,F u→ℂ) (η : ℂ)
    (m : Top) (t : Fin 2→ℂ) (p : TensorIndex a b c) :
    eval t (shortTopPoly0812 R next outA outB σ η m p) =
      shortTopColumn0812 R next outA outB σ η (t 0) (t 1) m p := by
  rcases m with ⟨u,⟨h,k⟩|(⟨l,h⟩|⟨h,k⟩)⟩ <;>
    simp only [shortTopPoly0812,shortTopColumn0812,Sum.elim_inl,Sum.elim_inr,
      map_add,map_mul,eval_C,eval_X,pureCyclic2258,shortTilt0812] <;> ring

#print axioms short_residual_poly_read0812
#print axioms short_top_poly_read0812
end
end RectangularH3.X2
