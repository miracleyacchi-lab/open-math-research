import SecondSlice142
namespace RectangularH3.Second
open scoped BigOperators
def pathMarks {K : Type*} [Field K] {c r : ℕ} (f L : ℕ)
    (t : Fin r) (k : Fin c) : K :=
  if t.val < c then
    if t.val = k.val then 1 else 0
  else if k.val*f < (t.val-c+1)*L ∧ (t.val-c)*L < (k.val+1)*f then 1 else 0
theorem grid_of_path_checks {a b c r p n f L : ℕ} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (hlen : c+n ≤ r)
    (h : ∀ S : Fin c → Fin a → Fin b → ZMod p,
      (∀ t k, (∑ i : Fin a, ∑ j : Fin b, x t i * y t j * S k i j) = 0) →
      (∀ (k : Fin c) i, (∑ j : Fin b, y (Fin.castLE (by omega : c ≤ r) k) j * S k i j) = 0) →
      (∀ (k : Fin c) j, (∑ i : Fin a, x (Fin.castLE (by omega : c ≤ r) k) i * S k i j) = 0) →
      (∀ (j : Fin n) i,
        (∑ v : Fin b, y ⟨c+j, by have := j.isLt; omega⟩ v *
          ∑ k : Fin c, if k.val*f < (j.val+1)*L ∧ j.val*L < (k.val+1)*f then S k i v else 0) = 0) →
      (∀ (j : Fin n) v,
        (∑ i : Fin a, x ⟨c+j, by have := j.isLt; omega⟩ i *
          ∑ k : Fin c, if k.val*f < (j.val+1)*L ∧ j.val*L < (k.val+1)*f then S k i v else 0) = 0) →
      ∀ k i j, S k i j = 0) :
    GridSpan a b c r := by
  apply grid_of_slice_checks x y (pathMarks f L)
  intro S hr hl hri
  have first (k : Fin c) (i : Fin a) (j : Fin b) :
      mixed (pathMarks f L : Fin r → Fin c → ZMod p) S (Fin.castLE (by omega : c ≤ r) k) i j = S k i j := by
    have hk := k.isLt
    simp [mixed, pathMarks, hk, ite_mul, ← Fin.ext_iff]
  have late (b' : Fin n) (i : Fin a) (j : Fin b) :
      mixed (pathMarks f L : Fin r → Fin c → ZMod p) S ⟨c+b', by have := b'.isLt; omega⟩ i j =
      ∑ k : Fin c, if k.val*f < (b'.val+1)*L ∧ b'.val*L < (k.val+1)*f then S k i j else 0 := by
    have hh : ¬ c + b'.val < c := by omega
    simp [mixed, pathMarks, hh, ite_mul]
  exact h S hr
    (fun k i => by simpa only [first] using hl (Fin.castLE (by omega : c ≤ r) k) i)
    (fun k j => by simpa only [first] using hri (Fin.castLE (by omega : c ≤ r) k) j)
    (fun j i => by simpa only [late] using hl ⟨c+j, by have := j.isLt; omega⟩ i)
    (fun j v => by simpa only [late] using hri ⟨c+j, by have := j.isLt; omega⟩ v)
#print axioms grid_of_path_checks
end RectangularH3.Second
