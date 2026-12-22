import X2ShortResidualRead0812
namespace RectangularH3.X2
noncomputable section
open Matrix MvPolynomial G29OneTarget
open scoped BigOperators
variable {a b c r : ℕ}
variable {B Q T W WP WC I J : Fin a→Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀g,Fintype (I g)] [∀g,Fintype (J g)]
local notation "F" => Site0203 B Q T
local notation "Raw" => X2RawReceiver0134 ℂ (Fin a) (Fin b) (Fin c) B Q T W WP WC
local notation "Col[" i "," j "," s "," se "]" =>
  (Σg,FullE0711 (W:=W) (WP:=WP) (WC:=WC) i j s se g)

/-- Genuine output columns of the one accepted literal table are obtained
by the exact original menu: fixed receiver, owner, label, coefficients. -/
theorem short_table_physical_read0812 (R : Raw) (e : Fin r ≃ Σu,F u)
    (P : ∀g,(Fin b→ℂ)→ₗ[ℂ](I g→ℂ))
    (Z : ∀g,(Fin c→ℂ)→ₗ[ℂ](J g→ℂ))
    (next outA outB : Fin a→Fin a) (shift : ∀u,F u→ℂ)
    (i j : Fin a→Fin a) (s : Fin a→Finset (rawBasic0134 (B:=B)))
    (se : Fin a→Finset (Σu,Q u⊕T u))
    (v : ∀c : Col[i,j,s,se],F (next (fullTableMenu0711 R i j s se c).owner)→ℂ)
    (t : Fin 3→ℂ) (hη : t 0≠0) (p : Σg,I g×J g) (l : Col[i,j,s,se]) :
    let σ (u : Fin a) (h : F u) := ((shortCollapsedRaw0711 R).donor u).slope h + t 0*shift u h
    let m := fullTableMenu0711 R i j s se l
    shortProjection0812 P Z (shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
        l.1 m.owner m.kind m.mark m.coeff (v l)) p =
      shortFullActualL0711 R P Z next outA outB shift i j s se v t p l := by
  classical
  intro σ m
  rcases p with ⟨g,ij⟩
  let D := {(R.donor m.owner).project (P g) (Z g) with slope:=σ m.owner}
  let A := (if g=outA m.owner then 1 else 0:ℂ) * primaryDifference0134 D m.mark m.coeff ij
  let B' := (if g=outB m.owner then 1 else 0:ℂ) *
      (-(m.mark.elim (fun _=>0) (fun _=>(t 0)⁻¹) *
        ∑l,m.coeff l*(σ m.owner (.inl l)-σ m.owner m.mark)⁻¹*D.y (.inl l) ij.1)*D.z m.mark ij.2)
  let CP : MvPolynomial (Fin 3) ℂ :=
      ∑ k : F (next m.owner),
        (X 0*X 2*(C (((shortCollapsedRaw0711 R).donor (next m.owner)).slope k) + X 0*C (shift _ k)) *
          C (if g=next (next m.owner) then 1 else 0) +
         X 0*X 2*X 1*C ((R.donor (next m.owner)).speed k *
          (if g=outA (next m.owner) then 1 else 0)) +
         X 2*X 1*C (k.elim (fun _=>0) (fun _=>1) *
          (if g=outB (next m.owner) then 1 else 0))) *
        C (v l k * P g ((R.donor (next m.owner)).y k) ij.1 *
          Z g ((R.donor m.owner).z m.mark) ij.2)
  let Corr := (t 0*t 2) * ∑ k,v l k *
      (shortTilt0812 R next outA outB σ (t 0) (t 1) (next m.owner) k g *
        P g ((R.donor (next m.owner)).y k) ij.1 * Z g ((R.donor m.owner).z m.mark) ij.2)
  have hc : eval t CP = Corr := by
    simp only [CP,Corr,map_sum,map_mul,map_add,eval_X,eval_C]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [shortTilt0812,shortVel0812,σ,Pi.single_apply]
    cases k <;> simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul] <;> field_simp [hη] <;> ring
  have hd : shortProjection0812 P Z (shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
      l.1 m.owner 1 m.mark m.coeff (v l)) ⟨g,ij⟩ = A+B'+Corr :=
    short_diff_projection0812 R e P Z next outA outB σ (t 0) (t 1) (t 2)
      l.1 m.owner g m.mark m.coeff (v l) ij
  by_cases h0 : m.kind=0
  · have hL : shortFullActualL0711 R P Z next outA outB shift i j s se v t ⟨g,ij⟩ l =
        if g=l.1 then P g ((R.donor m.owner).y m.mark) ij.1 * Z g ((R.donor m.owner).z m.mark) ij.2 else 0 := by
      simp [shortFullActualL0711,m,h0,ordinary0134,LiteralDonor0134.project,shortCollapsedRaw0711]
    rw [hL]
    simp only [shortPhysicalColumn0812,h0,if_true,short_projection_pure0812]
    by_cases h : g=l.1 <;> simp [h]
  · by_cases h1 : m.kind=1
    · have hL : shortFullActualL0711 R P Z next outA outB shift i j s se v t ⟨g,ij⟩ l =
          A+B'+eval t CP := by
        simp only [shortFullActualL0711,show (fullTableMenu0711 R i j s se l).kind=1 from h1,if_true]
        rfl
      rw [hL,hc]
      -- Use only the kind equality (the dependent mark and coefficient stay fixed).
      rw [show shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
          l.1 m.owner m.kind m.mark m.coeff (v l) =
            shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
              l.1 m.owner 1 m.mark m.coeff (v l) from congrArg
                (fun k=>shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
                  l.1 m.owner k m.mark m.coeff (v l)) h1]
      exact hd
    · have hL : shortFullActualL0711 R P Z next outA outB shift i j s se v t ⟨g,ij⟩ l =
          t 0*(A+B'+eval t CP) := by
        simp only [shortFullActualL0711,show (fullTableMenu0711 R i j s se l).kind≠0 from h0,show (fullTableMenu0711 R i j s se l).kind≠1 from h1,if_false]
        rfl
      rw [hL,hc]
      have hh : shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
          l.1 m.owner m.kind m.mark m.coeff (v l) =
        t 0 • shortPhysicalColumn0812 R next outA outB σ (t 0) (t 1) (t 2)
          l.1 m.owner 1 m.mark m.coeff (v l) := by
        simp [shortPhysicalColumn0812,h0,h1]
      rw [hh,map_smul,Pi.smul_apply,smul_eq_mul,hd]
#print axioms short_table_physical_read0812
end
end RectangularH3.X2
