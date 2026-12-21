import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.V21Windows

def wrapPred (a h : ℕ) : ℕ := a - 1 - h % a

def tripleWeight (a h A Q Z u : ℕ) : ℕ :=
  A * u + Q * ((u+h) % a) + Z * ((u+2*h) % a)

private theorem mod_advance {a z d : ℕ} (h : z % a + d < a) :
    (z+d)%a = z%a+d := by
  calc
    _ = (z%a + d%a)%a := Nat.add_mod _ _ _
    _ = _ := by
      rw [Nat.mod_eq_of_lt (show d<a by omega), Nat.mod_eq_of_lt h]

private theorem at_wrap_pred {a z h : ℕ} (hz : z<a)
    (hw : (z+h)%a=a-1) : z=wrapPred a h := by
  have ha : 0<a := by omega
  have hh := Nat.mod_lt h ha
  have he : (z+h)%a = (z+h%a)%a := by
    rw [Nat.add_mod z h a, Nat.mod_eq_of_lt hz]
  have hv : z+h%a < a := by
    by_contra! hn
    have hl : z+h%a-a < a := by omega
    have he' : (z+h%a)%a=z+h%a-a :=
      (Nat.mod_eq_sub_mod hn).trans (Nat.mod_eq_of_lt hl)
    rw [he,he'] at hw
    omega
  rw [he, Nat.mod_eq_of_lt hv] at hw
  unfold wrapPred
  omega

/-- V21 V.6: for any natural residue u, advance to the first peak
immediately preceding a wrap. The proof also covers h=0 and tied peaks. -/
theorem three_residue_peak2320 {a h A Q Z u : ℕ} (hu : u<a) :
    tripleWeight a h A Q Z u ≤
      max (tripleWeight a h A Q Z (wrapPred a 0))
        (max (tripleWeight a h A Q Z (wrapPred a h))
             (tripleWeight a h A Q Z (wrapPred a (2*h)))) := by
  have ha : 0<a := by omega
  let x := (u+h)%a
  let y := (u+2*h)%a
  let m := max u (max x y)
  let d := a-1-m
  have hx : x<a := Nat.mod_lt _ ha
  have hy : y<a := Nat.mod_lt _ ha
  have hm : m<a := max_lt hu (max_lt hx hy)
  have h₁ : u≤m := le_max_left _ _
  have h₂ : x≤m := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : y≤m := (le_max_right _ _).trans (le_max_right _ _)
  have hd : m+d=a-1 := by dsimp [d]; omega
  have uz : u+d<a := by omega
  have xz : x+d<a := by omega
  have yz : y+d<a := by omega
  have hX : (u+d+h)%a=x+d := by
    rw [show u+d+h=u+h+d by omega]
    exact mod_advance xz
  have hY : (u+d+2*h)%a=y+d := by
    rw [show u+d+2*h=u+2*h+d by omega]
    exact mod_advance yz
  have hW : tripleWeight a h A Q Z u ≤ tripleWeight a h A Q Z (u+d) := by
    unfold tripleWeight
    rw [hX,hY]
    change A*u+Q*x+Z*y ≤ A*(u+d)+Q*(x+d)+Z*(y+d)
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A (by omega))
      (Nat.mul_le_mul_left Q (by omega))) (Nat.mul_le_mul_left Z (by omega))
  apply hW.trans
  have hmax : m=u ∨ m=x ∨ m=y := by
    by_cases hux : max x y ≤ u
    · exact Or.inl (max_eq_left hux)
    · have hux' : u ≤ max x y := by omega
      rw [show m = max u (max x y) from rfl, max_eq_right hux']
      by_cases hxy : y ≤ x
      · exact Or.inr (Or.inl (max_eq_left hxy))
      · exact Or.inr (Or.inr (max_eq_right (by omega)))
  rcases hmax with he|he|he
  · have heq : u+d = wrapPred a 0 := by
      simp only [wrapPred, Nat.zero_mod, Nat.sub_zero]
      omega
    rw [heq]
    exact le_max_left _ _
  · have heq := at_wrap_pred uz (show (u+d+h)%a=a-1 by omega)
    rw [heq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have heq := at_wrap_pred uz (show (u+d+2*h)%a=a-1 by omega)
    rw [heq]
    exact (le_max_right _ _).trans (le_max_right _ _)

#print axioms three_residue_peak2320

end RectangularH3.V21Windows
