import WideForestPayment39

/-! All offsets through the first full-width threshold. The criterion
j(a−j)≤2a includes every j=2, and the sharp j=3,a=9 case. -/
namespace RectangularH3.Wide29.Forest39
variable {s j A b c δ l : ℕ}

theorem wide_charge (hd : δ≤j*s)
    (wide : 2*(s+2)*s*s≤b) : (s+2)*δ*(j*s+δ)≤j*j*b := by
  calc
    _ ≤ (s+2)*(j*s)*(j*s+j*s) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (show j*s+δ≤j*s+j*s by omega)
    _ = j*j*(2*(s+2)*s*s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ wide

theorem all_offsets (H : Strict (s+2) b c) (hj : 2≤j) (ht : 2*j<s+2)
    (he : deficit (s+2) b c=j*(b+s)+δ)
    (hd : 1≤δ) (hu : δ≤j*s) (hl : 2≤l)
    (hb : (j*s+2)*l≤b) (wide : 2*(s+2)*s*s≤b)
    (hi : j∣s+2-j) (small : j*(s+2-j)≤2*(s+2))
    (G : ∀ q, l≤q → Scaled (s+2) q (j*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have rem := Nat.mod_lt (b+s) (show 0<δ by omega)
  apply integral_tail H hj ht he hd hl
    ((Nat.mul_le_mul_right l (show δ+2≤j*s+2 by omega)).trans hb)
    (dvd_mul_of_dvd_left hi δ) (wide_charge hu wide) _ G
  calc
    _ ≤ 2*(s+2)*((b+s)%δ) := Nat.mul_le_mul_right _ small
    _ = (s+2)*(2*((b+s)%δ)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem eight_run (H : Strict 8 b c) (he : deficit 8 b c=2*(b+6)+δ)
    (hd : 1≤δ) (hu : δ≤12) (hl : 2≤l)
    (hb : 14*l≤b) (wide : 576≤b)
    (G : ∀ q, l≤q → Scaled 8 q (2*q+1) 1 (q-6)) :
    GridSpan 8 b c (expected 8 b c) :=
  all_offsets (s:=6) (j:=2) H (by decide) (by decide) he hd hu hl hb wide
    (by decide) (by decide) G

theorem nine_run (H : Strict 9 b c) (he : deficit 9 b c=3*(b+7)+δ)
    (hd : 1≤δ) (hu : δ≤21) (hl : 2≤l)
    (hb : 23*l≤b) (wide : 882≤b)
    (G : ∀ q, l≤q → Scaled 9 q (3*q+1) 1 (q-7)) :
    GridSpan 9 b c (expected 9 b c) :=
  all_offsets (s:=7) (j:=3) H (by decide) (by decide) he hd hu hl hb wide
    (by decide) (by decide) G

#print axioms all_offsets
#print axioms eight_run
#print axioms nine_run
end RectangularH3.Wide29.Forest39
