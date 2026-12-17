import SecondPath142
namespace RectangularH3.Second
open Matrix
open scoped BigOperators
def radialMatrix {a b r p : ℕ} (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) :
    Matrix (Fin r) (Fin a × Fin b) (ZMod p) := fun t ij => x t ij.1 * y t ij.2
def ownArm {a b p : ℕ} (x : Fin a → ZMod p) (y : Fin b → ZMod p) :
    Matrix (Fin a ⊕ Fin b) (Fin a × Fin b) (ZMod p) := fun s ij =>
  match s with
  | .inl i => if i = ij.1 then y ij.2 else 0
  | .inr j => if j = ij.2 then x ij.1 else 0
theorem ownArm_left {a b p : ℕ} (x : Fin a → ZMod p) (y : Fin b → ZMod p)
    (S : Fin a × Fin b → ZMod p) (i : Fin a) :
    (ownArm x y).mulVec S (.inl i) = ∑ j, y j * S (i,j) := by
  simp [ownArm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
theorem ownArm_right {a b p : ℕ} (x : Fin a → ZMod p) (y : Fin b → ZMod p)
    (S : Fin a × Fin b → ZMod p) (j : Fin b) :
    (ownArm x y).mulVec S (.inr j) = ∑ i, x i * S (i,j) := by
  simp [ownArm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
theorem secondSlice_basis_of_two_kernels143 {a b c r p e f : ℕ}
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (hcr : c ≤ r)
    (W : Matrix (Fin a × Fin b) (Fin e) (ZMod p))
    (H : Fin c → Matrix (Fin e) (Fin f) (ZMod p))
    (hW : ∀ S, (radialMatrix x y).mulVec S = 0 → ∃ u, W.mulVec u = S)
    (hH : ∀ k u, (ownArm (x (Fin.castLE hcr k)) (y (Fin.castLE hcr k)) * W).mulVec u = 0 →
      ∃ v, (H k).mulVec v = u)
    (k : Fin c) (S : Fin a → Fin b → ZMod p)
    (hr : ∀ t, (∑ i : Fin a, ∑ j : Fin b, x t i * y t j * S i j) = 0)
    (hl : ∀ i, (∑ j : Fin b, y (Fin.castLE hcr k) j * S i j) = 0)
    (hh : ∀ j, (∑ i : Fin a, x (Fin.castLE hcr k) i * S i j) = 0) :
    ∃ v, (fun i j => (W * H k).mulVec v (i,j)) = S := by
  let T : Fin a × Fin b → ZMod p := fun q => S q.1 q.2
  have hT : (radialMatrix x y).mulVec T = 0 := by
    funext t
    simpa [radialMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, T] using hr t
  obtain ⟨u, hu⟩ := hW T hT
  have hU : (ownArm (x (Fin.castLE hcr k)) (y (Fin.castLE hcr k)) * W).mulVec u = 0 := by
    rw [← Matrix.mulVec_mulVec, hu]
    funext z
    cases z with
    | inl i => exact (ownArm_left _ _ _ _).trans (hl i)
    | inr j => exact (ownArm_right _ _ _ _).trans (hh j)
  obtain ⟨v,hv⟩ := hH k u hU
  refine ⟨v, ?_⟩
  rw [← Matrix.mulVec_mulVec, hv, hu]
theorem sum_owned_mulVec {a b c f p n : ℕ}
    (owner : Fin c → Fin n) (j : Fin n)
    (B : Fin c → Matrix (Fin a × Fin b) (Fin f) (ZMod p))
    (u : Fin c → Fin f → ZMod p) (q : Fin a × Fin b) :
    let D : Matrix (Fin a × Fin b) ({k : Fin c // owner k = j} × Fin f) (ZMod p) :=
      fun i kd => B kd.1.val i kd.2
    D.mulVec (fun kd => u kd.1.val kd.2) q =
      ∑ k ∈ Finset.univ.filter (fun k => owner k = j), (B k).mulVec (u k) q := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simpa using (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun k => owner k = j) (fun k => ∑ d, B k q d * u k d))
#print axioms secondSlice_basis_of_two_kernels143
#print axioms sum_owned_mulVec
end RectangularH3.Second
