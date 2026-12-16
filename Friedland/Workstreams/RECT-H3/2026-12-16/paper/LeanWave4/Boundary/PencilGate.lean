import PencilPlateau

/-! A single direct arithmetic test, without a search over core widths. -/
namespace RectangularH3.Packing

variable {a b c : ℕ}

def HasPencilCover (a b c : ℕ) : Prop :=
  let E := deficit a b c
  let d := E-L a b
  let k := E/d
  0 < d ∧ d ∣ E ∧ a+2 ≤ k ∧ k ≠ 2*a-1

theorem grid_of_pencil_cover (h : Strict a b c) (hg : HasPencilCover a b c) :
    GridSpan a b c (expected a b c) := by
  let E := deficit a b c
  let d := E-L a b
  let k := E/d
  change 0 < d ∧ d ∣ E ∧ a+2 ≤ k ∧ k ≠ 2*a-1 at hg
  obtain ⟨hd,hm,hk,hne⟩ := hg
  let u := k+1-a
  let q := k-2
  let t := d-1
  have hD : E=d*k := (Nat.mul_div_cancel' hm).symm
  have hD' : d*(k-1) = E-d := by
    rw [Nat.mul_sub,Nat.mul_one,← hD]
  have hL : L a b = d*(k-1) := by
    have hLE : L a b ≤ E := (Nat.lt_of_sub_pos hd).le
    exact (Nat.sub_sub_self hLE).symm.trans hD'.symm
  have hdk : d*(k-1)=(d-1)*(k-1)+(k-1) := by
    conv_lhs => rw [show d=(d-1)+1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  have hU : 3 ≤ u := by dsimp [u]; omega
  have hx : q+2=k := by dsimp [q]; omega
  have hy : q+1=k-1 := by dsimp [q]; omega
  have hz : t+1=d := by dsimp [t]; omega
  apply strict_pencils_grid (u := u) (q := q) (num := t) h hU
  · dsimp [u]; omega
  · rw [hx]
    dsimp [u]
    omega
  · rw [hy]
    change b = u + (d-1)*(k-1)
    unfold L at hL
    have := h.first
    dsimp [u]
    omega
  · rw [hz,hx,← hD]

#print axioms grid_of_pencil_cover
end RectangularH3.Packing
