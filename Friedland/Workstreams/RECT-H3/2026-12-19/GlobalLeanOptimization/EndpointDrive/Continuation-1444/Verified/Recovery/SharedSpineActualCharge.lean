import SharedSpineActualFloor

namespace RectangularH3.SharedSpine

/-- No cast of a negative Nat subtraction. The outer max absorbs it. -/
theorem cast_halfK (b f n : ℕ) :
    let d := f+n
    let t := halfT b d n
    let C : ℚ := max (((t:ℚ)+1)*((f:ℚ)+2*(n:ℚ)))
      (((t:ℚ)+2)*((f:ℚ)+(n:ℚ)))
    (halfK b d n f : ℚ) = max ((n:ℚ)*(t:ℚ))
      (((b:ℚ)+(n:ℚ))-C+(n:ℚ)*(t:ℚ)) := by
  dsimp only
  let d := f+n
  let t := halfT b d n
  let cap := halfCap d f (t+1)
  let C : ℚ := max (((t:ℚ)+1)*((f:ℚ)+2*(n:ℚ)))
    (((t:ℚ)+2)*((f:ℚ)+(n:ℚ)))
  have hcap : (cap:ℚ) = max (((d:ℚ)*((t:ℚ)+1))) ((d:ℚ)+(f:ℚ)*((t:ℚ)+1)) := by
    simp [cap, halfCap, Nat.cast_max, Nat.cast_mul, Nat.cast_add]
  have hC : C = (cap:ℚ)+(n:ℚ)*(t:ℚ)+(n:ℚ) := by
    dsimp only [C]
    rw [hcap, ← max_add_add_right, ← max_add_add_right]
    congr 1 <;> dsimp only [d] <;> push_cast <;> ring
  have hsub : (b:ℚ)+(n:ℚ)-C+(n:ℚ)*(t:ℚ) = (b:ℚ)-(cap:ℚ) := by rw [hC]; ring
  change ((max (n*t) (b-cap) : ℕ):ℚ) =
    max ((n:ℚ)*(t:ℚ)) ((b:ℚ)+(n:ℚ)-C+(n:ℚ)*(t:ℚ))
  rw [hsub]
  rcases le_total cap b with H | H
  · simp only [Nat.cast_max, Nat.cast_mul, Nat.cast_sub H]
  · have hZ : (b:ℚ) - (cap:ℚ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast H)
    have hn' : 0 ≤ (n:ℚ)*(t:ℚ) := by positivity
    rw [Nat.sub_eq_zero_of_le H, max_eq_left (Nat.zero_le _),
      max_eq_left (hZ.trans hn')]
    push_cast
    rfl

/-- Exact literal-parameter half-width exclusion; the contact inequality
remains a hypothesis specifically on the same actual record. -/
theorem actual_half_width_no_charge {a b c : ℕ} (hs : Strict a b c)
    (ha : 13 ≤ a) (hF : L a b+10 ≤ deficit a b c)
    (hD : 2*(deficit a b c-b) ≤ b) :
    let n := a-2
    let f := deficit a b c-L a b
    let d := deficit a b c-b
    let k := halfK b d n f
    let u : ℚ := (f:ℚ)/(L a b:ℚ)
    let alpha : ℚ := 1-(L a b:ℚ)/(c:ℚ)
    ¬ (k:ℚ)*u < (1+u)*(1/alpha+u) := by
  dsimp only
  let n := a-2
  let f := deficit a b c-L a b
  let d := deficit a b c-b
  let l := L a b
  let e := deficit a b c
  let k := halfK b d n f
  let u : ℚ := (f:ℚ)/(l:ℚ)
  let alpha : ℚ := 1-(l:ℚ)/(c:ℚ)
  change ¬ (k:ℚ)*u < (1+u)*(1/alpha+u)
  have hn : 10 ≤ n := by dsimp only [n]; omega
  have hlNat : l = b+n := by
    dsimp only [l, n]
    change a+b-2 = b+(a-2)
    omega
  have hd : d=f+n := by
    change l+10 ≤ e at hF
    change e-b = e-l+n
    omega
  have hf : 10 ≤ f := by change 10 ≤ e-l; change l+10≤e at hF; omega
  change 2*d ≤ b at hD
  have hb : 42 ≤ b := by dsimp only [n] at hn hd; omega
  have he : e ≤ b+b/2 := by
    have hdval : d=e-b := rfl
    omega
  let t := halfT b d n
  have ht : 1 ≤ t := halfT_pos (by omega) (by omega) hD
  have hl : (0:ℚ)<(l:ℚ) := by exact_mod_cast (show 0<l by omega)
  have hu : u ≤ 1 := (div_le_one hl).2 (by exact_mod_cast (show f ≤ l by omega))
  have hA : (838/1000 : ℚ) ≤ alpha := halfHighAlpha hs ha he hb
  have hK := cast_halfK b f n
  dsimp only at hK
  rw [← hd] at hK
  have hlRat : (l:ℚ) = (b:ℚ)+(n:ℚ) := by exact_mod_cast hlNat
  rw [← hlRat] at hK
  change (k:ℚ) = _ at hK
  rw [hK]
  exact half_width_no_charge alpha (n:ℚ) (f:ℚ) (t:ℚ) (l:ℚ) hA
    (by exact_mod_cast hn) (by exact_mod_cast hf) (by exact_mod_cast ht) hl hu

#print axioms cast_halfK
#print axioms actual_half_width_no_charge
end RectangularH3.SharedSpine
