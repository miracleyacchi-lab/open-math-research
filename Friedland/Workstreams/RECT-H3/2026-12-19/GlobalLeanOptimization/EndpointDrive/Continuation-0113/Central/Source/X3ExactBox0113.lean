import CentralCorner0005
import X3SignedCore0113
import X4ClippedTree0113

namespace RectangularH3.V21Windows

open scoped Nat

structure X3Stats0113 where
  m0 : ℤ
  m1 : ℤ
  d0 : ℤ
  d1 : ℤ
  D0 : ℤ
  D1 : ℤ
  k0 : ℤ
  k1 : ℤ
  l1 : ℤ
  S1 : ℤ
  A : ℤ
  GN : ℤ
  GD : ℤ

def x3Stats0113 (a : ℕ) (Q : Rect) : X3Stats0113 :=
  let B := Q.b₀
  let H := Q.b₁
  let T := Q.t₀
  let U := Q.t₁
  let r := centralRank a
  let den := centralDenom a
  let m0 : ℤ := ((r B T)/a : ℕ)
  let m1 : ℤ := ((r H U)/a : ℕ)
  let d0 : ℤ := if B=H then (((2*r B T)/a : ℕ) : ℤ)-B else ((B*T/(den B T) : ℕ) : ℤ)
  let d1 : ℤ := if B=H then ((((2*r B U) ⌈/⌉ a : ℕ)) : ℤ)-B
    else (((a*H*U+2*den H U) ⌈/⌉ (a*den H U) : ℕ) : ℤ)
  let D0 : ℤ := if B=H then 2*m0-B else d0-1
  let D1 : ℤ := if B=H then 2*m1-B else d1
  let l1 : ℤ := (a:ℤ)-2+U-
    (if B=H then (((2*r B U)/a : ℕ) : ℤ)-B else (((B*U)/(den B U) : ℕ) : ℤ))
  let E := centralE a
  ⟨m0,m1,d0,d1,D0,D1, (((E B U)/a : ℕ) : ℤ), (((E H T) ⌈/⌉ a : ℕ) : ℤ), l1,
    (((den H U-1) ⌈/⌉ a : ℕ) : ℤ),
    ((((a-1)*(2*H+U+a-4))/a+4 : ℕ) : ℤ),
    ((B*max 6 (sideL a B-U) : ℕ) : ℤ),((2*sideL a B+min U (sideL a B-6) : ℕ) : ℤ)⟩

def x3ZeroG0113 (S : X3Stats0113) : ℤ := S.A/S.D0
def x3WideG0113 (S : X3Stats0113) : ℤ := (S.A+S.D1-1)/S.D0

def x3ZeroRoute0113 (a : ℕ) (S : X3Stats0113) : Prop :=
  2*S.d1≤S.m0-x3ZeroG0113 S ∨
    ((x3ZeroG0113 S+3)*(a:ℤ)+3)*S.GD≤(a:ℤ)*S.GN

instance (a : ℕ) (S : X3Stats0113) : Decidable (x3ZeroRoute0113 a S) := by
  unfold x3ZeroRoute0113
  infer_instance

def x3Gstar0113 (a : ℕ) (S : X3Stats0113) : ℤ :=
  if x3ZeroRoute0113 a S then x3ZeroG0113 S else x3WideG0113 S

def x3Forbidden0113 (a : ℕ) (S : X3Stats0113) : ℤ :=
  max 0 (x3WideG0113 S-max (S.m0-2*S.d1) (x3J0113 a S.GN S.GD))

/-- The C++ companion source computes the loss as the minimum of the
two clipped losses. This is the exact signed paper w*. -/
theorem x3_loss_codegen0113 (a : ℕ) (S : X3Stats0113) :
    x3Forbidden0113 a S =
      min (max 0 (2*S.d1-S.m0+x3WideG0113 S))
          (max 0 (x3WideG0113 S-x3J0113 a S.GN S.GD)) := by
  unfold x3Forbidden0113
  omega

def x3Tests0113 (a : ℕ) (S : X3Stats0113) : Prop :=
  let g := x3Gstar0113 a S
  let v := ((a:ℤ)-3)*S.m0-g-2-S.S1
  let w := ((a:ℤ)-2)*S.D0-S.d1-g-2-S.S1
  1≤S.D0 ∧ 2≤S.d0 ∧ 0<S.GD ∧ 3*S.GD≤(a:ℤ)*S.GN ∧
    (S.d1<S.k0 ∨ (3*(a:ℤ)+6)*S.GD<2*(a:ℤ)*S.GN) ∧
    (x3ZeroRoute0113 a S ∨ (a:ℤ)*x3Forbidden0113 a S<S.D0) ∧
    g+4≤S.D0 ∧ S.D1+1≤w ∧
    S.m1+1+(g+1)*S.l1≤v ∧
    S.d1-1+g*max 0 (S.k1-S.d0-1)+S.k1-1≤v

instance (a : ℕ) (S : X3Stats0113) : Decidable (x3Tests0113 a S) := by
  unfold x3Tests0113
  infer_instance

/-- No supplied corner data or truth bit. X4 computes the actual corners. -/
def x3Check0113 (a : ℕ) (R : Rect) : Bool :=
  decide (25≤a ∧ a≤R.b₀ ∧ 5≤R.t₀ ∧ R.b₀≤R.b₁ ∧ R.t₀≤R.t₁ ∧
    x3Tests0113 a (x3Stats0113 a R))

theorem x3_leaf_tests_sound0113 {a : ℕ} {R : Rect}
    (h : x3Check0113 a R=true) :
    25≤a ∧ a≤R.b₀ ∧ 5≤R.t₀ ∧ R.b₀≤R.b₁ ∧ R.t₀≤R.t₁ ∧
      x3Tests0113 a (x3Stats0113 a R) := of_decide_eq_true h

theorem x4_leaf_tests_sound0113 {a : ℕ} {R : Rect} {tree : X4Cert0113}
    (h : x4Check0113 x3Check0113 a R tree=true) :
    ∀ b t, OnRect a R b t → ∃ Q, OnRect a Q b t ∧ x3Tests0113 a (x3Stats0113 a Q) := by
  intro b t hb
  obtain ⟨Q,hQ,hc⟩ := x4_checked_cover0113 x3Check0113 a R tree h b t hb
  exact ⟨Q,hQ,(x3_leaf_tests_sound0113 hc).2.2.2.2.2⟩

def x3ZeroBox0113 : Rect := ⟨151,182,74,105⟩
def x3ShiftBox0113 : Rect := ⟨211,242,155,186⟩

theorem x3_zero_box0113 :
    x4Check0113 x3Check0113 25 x3ZeroBox0113 (.split .leaf .leaf)=true ∧
      x3ZeroRoute0113 25 (x3Stats0113 25 x3ZeroBox0113) := by
  constructor <;> decide +kernel

theorem x3_shift_box0113 :
    x4Check0113 x3Check0113 25 x3ShiftBox0113 .leaf=true ∧
      ¬ x3ZeroRoute0113 25 (x3Stats0113 25 x3ShiftBox0113) := by
  constructor <;> decide +kernel

#print axioms x3_loss_codegen0113
#print axioms x3_leaf_tests_sound0113
#print axioms x4_leaf_tests_sound0113
#print axioms x3_zero_box0113
#print axioms x3_shift_box0113

end RectangularH3.V21Windows
