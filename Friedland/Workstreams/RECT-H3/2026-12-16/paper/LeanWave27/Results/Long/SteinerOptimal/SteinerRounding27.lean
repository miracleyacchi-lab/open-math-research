import MixedOptimalArith26

namespace RectangularH3.ShortPencil.Steiner

/-- Exact owner cost: whenever the triple head q is efficient, a pair/triple
tiling has no rounding surcharge over ceil(c*q/3). -/
theorem unpadded_cost_iff {c r q : ℕ} (hc : c≠1) (hq : AdmissibleHead q) :
    c*q≤3*r ↔ ∃ u v, c=2*u+3*v ∧ u*((2*q+2)/3)+v*q≤r := by
  let p := (2*q+2)/3
  have hp : 2*q≤3*p ∧ 3*p≤2*q+1 := by unfold p; unfold AdmissibleHead at hq; omega
  constructor
  · intro hr
    let u := minPairPlanes c
    let v := maxTriplePlanes c
    have hu : u≤2 := by unfold u minPairPlanes; split <;> omega
    have hcv : c=2*u+3*v := by
      unfold u v maxTriplePlanes minPairPlanes
      split <;> omega
    have hmark : 3*(u*p+v*q)≤3*r+2 := by
      calc
        _ = u*(3*p)+3*v*q := by ring
        _ ≤ u*(2*q+1)+3*v*q := Nat.add_le_add_right (Nat.mul_le_mul_left u hp.2) _
        _ = c*q+u := by rw [hcv]; ring
        _ ≤ 3*r+2 := Nat.add_le_add hr hu
    exact ⟨u,v,hcv,show u*p+v*q≤r by omega⟩
  · rintro ⟨u,v,hcv,hmark⟩
    calc
      _ = u*(2*q)+3*v*q := by rw [hcv]; ring
      _ ≤ u*(3*p)+3*v*q := Nat.add_le_add_right (Nat.mul_le_mul_left u hp.1) _
      _ = 3*(u*p+v*q) := by ring
      _ ≤ 3*r := Nat.mul_le_mul_left 3 hmark

/-- If the triples could be bought at their exact proportional cost, two
pair repairs absorb *all* rounding.  The local orders 1 and 3 modulo 6
are essential: they give 3p ≤ 2q+1, rather than 2q+2. -/
theorem unpadded_head_budget {a c r E l q : ℕ} (hl : 0<l)
    (hc : c≠1) (hq : AdmissibleHead q) (hq₀ : 7≤q) (hqa : q≤a)
    (he : 3*E≤q*l) (hr : c*q≤3*r) : OptimizedMixBudget E l a c r := by
  obtain ⟨u,v,hcv,hm⟩ := (unpadded_cost_iff hc hq).mp hr
  let p := (2*q+2)/3
  have hp : 3≤p ∧ p≤q ∧ 2*q≤3*p := by unfold p; omega
  have hpair : 2*E≤p*l := by
    have h := Nat.mul_le_mul_right l hp.2.2
    rw [Nat.mul_assoc,Nat.mul_assoc] at h
    omega
  exact (optimized_mix_budget_iff hl).mpr
    ⟨u,v,p,q,hcv,hp.1,hp.2.1.trans hqa,hq,hqa,hm,hpair,he⟩

#print axioms unpadded_cost_iff
#print axioms unpadded_head_budget
end RectangularH3.ShortPencil.Steiner
