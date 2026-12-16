import PacketOverflowFrames

/-! Exact one-kernel filled-star coefficient map. Keep one right inverse of
F; each evaluation removes its own anchor coefficient by a genuine kernel
direction. No common pivot chart is lost. -/
namespace RectangularH3.Packet.Overflow
noncomputable section
variable {m k : ℕ}

def anchored (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ)
    (i : Fin m) (v : Fin k → ℂ) : Fin m → ℂ :=
  R v - (R v i / W i) • W

theorem anchored_zero (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (W : Fin m → ℂ)
    (i : Fin m) (v : Fin k → ℂ) (h : W i ≠ 0) :
    anchored R W i v i = 0 := by
  simp [anchored,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h]

theorem anchored_right
    (F : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hR : ∀ v, F (R v)=v)
    (W : Fin m → ℂ) (hW : F W=0) (i : Fin m) (v : Fin k → ℂ) :
    F (anchored R W i v)=v := by
  rw [anchored,map_sub,map_smul,hW,smul_zero,sub_zero,hR]

theorem anchored_recovers
    (F : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hR : ∀ v, F (R v)=v)
    (W : Fin m → ℂ) (hW : F W=0)
    (hker : ∀ u, F u=0 → ∃ t : ℂ, u=t • W)
    (i : Fin m) (h : W i ≠ 0) (u : Fin m → ℂ) (hu : u i=0) :
    anchored R W i (F u) = u := by
  let q := anchored R W i (F u)
  have hz : F (q-u)=0 := by rw [map_sub,anchored_right F R hR W hW,sub_self]
  obtain ⟨t,ht⟩ := hker (q-u) hz
  have he := congrFun ht i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show q i=0 from anchored_zero R W i _ h,
    hu,sub_zero] at he
  have h₀ : t=0 := by
    exact (mul_eq_zero.mp he.symm).resolve_right h
  rwa [h₀,zero_smul,sub_eq_zero] at ht

theorem coefficient_surj {I : Type*}
    (F : (Fin m → ℂ) →ₗ[ℂ] (Fin k → ℂ))
    (R : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (hR : ∀ v, F (R v)=v)
    (W : Fin m → ℂ) (hW : F W=0)
    (hker : ∀ u, F u=0 → ∃ t : ℂ, u=t • W)
    (i : Fin m) (h : W i≠0) (s : I ↪ Fin m) (hi : i ∉ Set.range s) :
    Function.Surjective (fun v : Fin k → ℂ => (fun j => anchored R W i v (s j))) := by
  intro q
  let u := Function.extend s q (fun _ => 0)
  have hu : u i=0 := by simp [u,show ¬ ∃ j, s j=i from hi]
  refine ⟨F u,?_⟩
  funext j
  simp only [anchored_recovers F R hR W hW hker i h u hu]
  exact s.injective.extend_apply q _ j

#print axioms coefficient_surj
end
end RectangularH3.Packet.Overflow
