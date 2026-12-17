import CenteredPlanFront103

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- The paper's onto full-pivot map is sufficient to produce every incoming
arm. The difference from the chosen donor lift lies in the true own span. -/
theorem incoming_arm_of_onto
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s : Fin r → ℂ) (p : Packet.Plan J x f s)
    (g : Fin a) (k : Fin r) {m n : ℕ}
    (own : Fin m → Fin r) (hown : ∀ i, x (own i) = Pi.single g 1)
    (don : Fin n → J) (hev : ∀ i, p.eval (don i)=k) (hk : f k = Pi.single g 1)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : Packet.QuotientSplit (labelRows y own) F)
    (honto : Function.Surjective
      (fun B : Fin n → ℂ => vecMul B (labelRows y (fun i => p.mid (don i)) * F)))
    (v : Packet.Coords b) :
    Packet.box (Pi.single g 1) v (z k) ∈ Packet.front x y z f s p := by
  obtain ⟨B,hB⟩ := honto (vecMul v F)
  let w := vecMul B (labelRows y (fun i => p.mid (don i)))
  have hd : vecMul (v-w) F = 0 := by
    rw [Matrix.sub_vecMul,show vecMul w F = vecMul v F from (Matrix.vecMul_vecMul _ _ _).trans hB,
      sub_self]
  obtain ⟨A,hA⟩ := (hF.exact (v-w)).mp hd
  apply incoming_arm_mem x y z f s p g k own hown don hev hk v A B
  rw [←vecMul_labelRows,←vecMul_labelRows,hA]
  exact (sub_add_cancel v w).symm

#print axioms incoming_arm_of_onto
end
end RectangularH3.Centered.AmbientCharge
