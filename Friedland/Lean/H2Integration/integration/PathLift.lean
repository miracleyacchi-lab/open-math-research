import PathMaps
namespace ResearchVerification.Friedland.RectH2.Chain
open Module LinearMap
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
variable {n h k w e t : ℕ} {low : Bool}

abbrev Domain (low : Bool) (n h k w e t : ℕ) := domOf (family low n h k w e t)
abbrev Target (low : Bool) (n h k w e t : ℕ) := codOf (family low n h k w e t)

def endpoint (t : ℕ) : (CanonicalMatrix.In t (t+1) → ℂ) →ₗ[ℂ] ℂ :=
  ((-1:ℂ)^t) • LinearMap.proj (Fin.last t,0)
theorem endpoint_spread (t : ℕ) (x : ℂ) : endpoint t (spread t x)=x := by
  change (-1:ℂ)^t*(gapOne t x).val (Fin.last t,0)=x
  rw [endpoint_values]
  simp only [Fin.val_zero,if_true,← mul_assoc,← mul_pow]
  simp

def extract (low : Bool) (n h k w e t : ℕ) : Domain low n h k w e t →ₗ[ℂ] Source n h k :=
  ((replicateMap (Fin n × Fin h) (endpoint t)).prodMap
    (replicateMap (Fin n × Fin k) (endpoint t))).comp
    ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _))
theorem extract_put (x : Source n h k) :
    extract low n h k w e t (put low n h k w e t x)=x := by
  exact Prod.ext (funext fun i => endpoint_spread t (x.1 i))
    (funext fun i => endpoint_spread t (x.2 i))

theorem full_pencil
    (B : Domain low n h k w e t →ₗ[ℂ] Target low n h k w e t)
    (R : Source n h k →ₗ[ℂ] Rows n h w (e*w))
    (hB : ∀ x, project low n h k w e t (B (put low n h k w e t x))=R x)
    (hr : finrank ℂ (range R)=min ((h+k)*n) (h*n+2*h*w+e*w))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧
      finrank ℂ (range (family low n h k w e t + θ • B)) =
        min (finrank ℂ (Domain low n h k w e t)) (finrank ℂ (Target low n h k w e t)) := by
  let u := (put low n h k w e t).codRestrict _ (put_ker low n h k w e t)
  have hc := (family_counts low n h k w e t).ranks
  apply projected_transfer _ B _ (project_zero low n h k w e t) R u LinearMap.id _ _ bad hb
  · exact LinearMap.ext fun x => (hB x).symm
  · rw [hc.1,hc.2]
    exact hr

#print axioms extract_put
#print axioms full_pencil
end
end ResearchVerification.Friedland.RectH2.Chain
