import ActualG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {b c : ℕ}
def retain (f : CornerRow b c → ℂ) : CornerRow b c → ℂ
  | .inr (.inl (_,false)) => 0
  | .inr (.inr (false,_)) => 0
  | q => f q

def retained : (CornerRow b c → ℂ) →ₗ[ℂ] (CornerRow b c → ℂ) where
  toFun := retain
  map_add' _ _ := by
    funext q
    rcases q with ⟨_,_⟩ | ⟨_,e⟩ | ⟨e,_⟩
    · rfl
    · cases e <;> simp [retain]
    · cases e <;> simp [retain]
  map_smul' _ _ := by
    funext q
    rcases q with ⟨_,_⟩ | ⟨_,e⟩ | ⟨e,_⟩
    · rfl
    · cases e <;> simp [retain]
    · cases e <;> simp [retain]

theorem quot_mem (S : Submodule ℂ (CornerRow b c → ℂ)) (ε dt ds : ℂ)
    (ht : dt ≠ 0) (hs : ds ≠ 0) (u₀ u : Fin b → ℂ) (v₀ v : Fin c → ℂ)
    (hr : radial ε dt ds u v ∈ S) (h0 : radial ε 0 0 u₀ v₀ ∈ S)
    (hy : pivotY ε v₀ ∈ S) (hz : pivotZ ε u₀ ∈ S) :
    quotStrip ε dt ds u₀ u v₀ v ∈ S.map retained := by
  have hm := S.smul_mem (dt*ds)⁻¹
    (S.sub_mem (S.sub_mem (S.sub_mem hr h0) (S.smul_mem dt hy)) (S.smul_mem ds hz))
  refine ⟨_,hm,?_⟩
  funext q
  have he : ((((dt*ds)⁻¹) •
    (radial ε dt ds u v - radial ε 0 0 u₀ v₀ - dt • pivotY ε v₀ - ds • pivotZ ε u₀)) : CornerRow b c → ℂ) q =
        normalized ε dt ds u₀ u v₀ v q := by
    simp [normalized,div_eq_mul_inv,mul_comm]
  have hp : retained (((dt*ds)⁻¹) •
    (radial ε dt ds u v - radial ε 0 0 u₀ v₀ - dt • pivotY ε v₀ - ds • pivotZ ε u₀)) q =
      retain (normalized ε dt ds u₀ u v₀ v) q := by
    rcases q with ⟨_,_⟩ | ⟨_,e⟩ | ⟨e,_⟩
    · exact he
    · cases e
      · rfl
      · exact he
    · cases e
      · rfl
      · exact he
  rw [hp]
  have hh := normalized_quot ε dt ds ht hs u₀ u v₀ v q
  rcases q with ⟨_,_⟩ | ⟨_,f⟩ | ⟨e,_⟩
  · exact hh
  · cases f <;> exact hh
  · cases e <;> exact hh

#print axioms quot_mem
end
end RectangularH3.G59
