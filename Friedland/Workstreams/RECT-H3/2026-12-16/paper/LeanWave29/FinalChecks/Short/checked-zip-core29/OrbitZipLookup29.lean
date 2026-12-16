import OrbitPackedDot28

/-! A two-entry inverse index for the second-factor weights.  The
coverage test is directional: a wrong extra slot can cause rejection,
but no true row can be skipped. -/
namespace RectangularH3.OrbitFixed28.Five.Packed
open Binary (checkRange checked)

def covered (rev : Nat) (l : Layout) (b n : Nat) : Bool :=
  checkRange (fun j =>
    let t := 2 * pick l.B n j
    (read rev t == j) || (read rev (t+1) == j)) b

def key (l : Layout) (n h i k : Nat) : Nat :=
  (n-(i%n + pick l.C n k)%n + h)%n

def visit (l : Layout) (d : Data) (a b c s f i k j : Nat) : Bool :=
  if j < b then
    let t := read d.encoder (j+b*k)
    let r := s+f
    (decide (t < d.cols) && (read d.decoder t == j+b*k)) &&
      Lanes.ok (full l d a b c s i j k r &&& centers r d.cols) (r*t+(r-1)) d.longMask
  else true

def both (rev : Nat) (l : Layout) (d : Data) (a b c s f n h k i : Nat) : Bool :=
  let t := 2 * key l n h i k
  visit l d a b c s f i k (read rev t) && visit l d a b c s f i k (read rev (t+1))

def sparse (rev : Nat) (l : Layout) (d : Data) (a b c s f n h : Nat) : Bool :=
  (covered rev l b n && validZip d a b c (s+f)) &&
    checkRange (fun k => checkRange (both rev l d a b c s f n h k) a) c

theorem visited {rev a b c s f n h k i j : Nat} {l : Layout} {d : Data}
    (hc : sparse rev l d a b c s f n h = true)
    (hi : i<a) (hj : j<b) (hk : k<c) (he : key l n h i k = pick l.B n j) :
    visit l d a b c s f i k j = true := by
  rw [sparse,Bool.and_eq_true,Bool.and_eq_true] at hc
  have ht := checked (checked hc.2 k hk) i hi
  have hv := checked (p:=fun j =>
    (read rev (2*pick l.B n j) == j) || (read rev (2*pick l.B n j+1) == j)) hc.1.1 j hj
  simp only [both,he,Bool.and_eq_true] at ht
  simp only [Bool.or_eq_true,beq_iff_eq] at hv
  rcases hv with hh|hh
  · rw [hh] at ht; exact ht.1
  · rw [hh] at ht; exact ht.2

#print axioms visited
end RectangularH3.OrbitFixed28.Five.Packed
