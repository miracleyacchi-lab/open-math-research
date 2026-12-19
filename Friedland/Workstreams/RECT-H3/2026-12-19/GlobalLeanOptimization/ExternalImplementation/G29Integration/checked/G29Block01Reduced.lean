import G29Block01PointProduct

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem residual_mul_scalar {K : Type*} [CommRing K] (u v w y z : K) :
    u * (v * z - w * z * y) = u * (v - y * w) * z := by ring

private theorem residual_literal_factor
    {K : Type*} [CommRing K] {m n : ℕ}
    (x u : Fin (m+1) → K) (y v : Fin (n+1) → K) (z : K) (p : Fin m) (q : Fin n) :
    G29Owned.residual x y (fun i j => u i * (v j * z)) p q =
      (u p.succ - x p.succ * u 0) * (v q.succ - y q.succ * v 0) * z :=
  (G29Owned.residual_outer x u y (fun i => v i * z) p q).trans
    (residual_mul_scalar (u p.succ - x p.succ * u 0) (v q.succ) (v 0) (y q.succ) z)

private theorem proj_apply_coords01 (T : Physical01 → F01) (k : Fin 2)
    (p : Fin 24) (q : Fin 46) :
    proj01 T (k,p,q) = residual01 k (slice01 k T) p q :=
  rfl

private theorem reduced_entry01 (k : Fin 2) (p : Fin 24) (q : Fin 46) (j : Fin 2208) :
    reducedMod01 (k,p,q) j =
      residual01 k (slice01 k (fun t => modLiteral01 t (.inr j))) p q :=
  (Matrix.of_apply (fun qi idx => proj01 (fun t => modLiteral01 t (.inr idx)) qi)
    (k,p,q) j).trans (proj_apply_coords01 (fun t => modLiteral01 t (.inr j)) k p q)

/-- Lean has reduced output coordinates as rows and the selected literal
directions as columns. The supplied finite-field diagnostic uses the transpose. -/
theorem reducedMod01_apply (k : Fin 2) (p : Fin 24) (q : Fin 46) (j : Fin 2208) :
    reducedMod01 (k,p,q) j =
      (literalXMod01 j p.succ - (xmod01 k p.succ / xmod01 k 0) * literalXMod01 j 0) *
      (literalYMod01 j q.succ - (ymod01 k q.succ / ymod01 k 0) * literalYMod01 j 0) *
      literalZMod01 j k :=
  (reduced_entry01 k p q j).trans
    ((congrArg (fun T => residual01 k T p q) (selected_slice_outer01 k j)).trans
      (residual_literal_factor (fun i => xmod01 k i / xmod01 k 0) (literalXMod01 j)
        (fun i => ymod01 k i / ymod01 k 0) (literalYMod01 j) (literalZMod01 j k) p q))

theorem reducedMod01_absent (k : Fin 2) (p : Fin 24) (q : Fin 46) (j : Fin 2208)
    (hk : k.val ∉ (selectedPoint01 j).2.2) : reducedMod01 (k,p,q) j = 0 := by
  rw [reducedMod01_apply]
  have hz : literalZMod01 j k = 0 := by
    simp [literalZMod01,intThird01,axisOfFin2,axisLift01,hk]
  simp [hz]

#print axioms reducedMod01_apply
end
end RectangularH3.External.G29
