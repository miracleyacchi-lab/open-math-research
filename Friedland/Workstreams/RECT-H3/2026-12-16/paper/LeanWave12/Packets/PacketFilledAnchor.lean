import PacketFilledCharge
import PacketMixedAnchor

namespace RectangularH3.Packet.Overflow
noncomputable section
variable {a b c r m d k : ℕ}

/-- Put one genuine F-kernel vector in one incoming evaluation only.
Its pivot sum is a combination of actual own last-leg rows. -/
theorem single_kernel_charge
    (x f : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s : Fin r → ℂ) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (P : Coords b →ₗ[ℂ] Coords k)
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (W : Coords m) (hW : P (∑ j, W j • y (inc j))=0) (i₀ : Fin m) :
    (fun ij : Fin m × Fin m => if ij.1=i₀ then W ij.2 else 0) ∈
      charges x y z f s (incoming_plan inc g hx hf hs) := by
  obtain ⟨u,hu⟩ := hP _ hW
  let w (ij : Fin m × Fin m) := if ij.1=i₀ then W ij.2 else 0
  let O (i : Fin m) (j : Fin d) := if i=i₀ then u j else 0
  have hh (i : Fin m) : (∑ j, w (i,j) • y (inc j)) =
      (0 : Coords b) + ∑ j, O i j • y (own j) := by
    by_cases hi : i=i₀
    · simp [w,O,hi,hu]
    · simp [w,O,hi]
  have h' := pivot_lift_relation x f y z s inc own g hx hf hs ho w 0 O hh
  have hzero (j : Fin m) : box g (0 : Coords b) (z (inc j)) = 0 := by
    funext p; simp [box]
  change pivotMap x y z f s (incoming_plan inc g hx hf hs) w ∈ tangentRows x y z
  simpa only [Pi.zero_apply,hzero,Finset.sum_const_zero,sub_zero] using h'

/-- The chosen kernel anchor is a true available derivative after all
other live crosses at that evaluation were obtained as non-anchor rows. -/
theorem actual_filled_anchor
    (x f V V' : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (s d₀ : Fin r → ℂ) (inc : Fin m → Fin r) (own : Fin d → Fin r)
    (g : Coords a) (hx : ∀ i j, x (inc i)=x (inc j))
    (hf : ∀ i, f (inc i)=g) (hs : Function.Injective (s ∘ inc))
    (ho : ∀ j, x (own j)=g)
    (P : Coords b →ₗ[ℂ] Coords k)
    (hP : ∀ Y, P Y=0 → ∃ v : Coords d, Y=∑ j, v j • y (own j))
    (W : Coords m) (hW : P (∑ j, W j • y (inc j))=0)
    (i₀ j₀ : Fin m) (hj : W j₀≠0)
    (hRows : ∀ j, j≠j₀ → W j=0 ∨
      innerDrift y z s V d₀ (inc i₀) (inc j) ∈ mixedStage x f V V' y z s d₀) :
    innerDrift y z s V d₀ (inc i₀) (inc j₀) ∈ mixedStage x f V V' y z s d₀ := by
  let w (ij : Fin m × Fin m) := if ij.1=i₀ then W ij.2 else 0
  apply restore_anchor x f V V' y z s d₀ (incoming_plan inc g hx hf hs) w
    (single_kernel_charge x f y z s inc own g hx hf hs ho P hP W hW i₀) (i₀,j₀)
  · simpa [w] using hj
  · rintro ⟨i,j⟩ hne
    by_cases hi : i=i₀
    · subst i
      have hn : j≠j₀ := fun hj => hne (Prod.ext rfl hj)
      simpa [w,incoming_plan] using hRows j hn
    · exact Or.inl (if_neg hi)

#print axioms actual_filled_anchor
end
end RectangularH3.Packet.Overflow
