import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.V24U2
set_option maxHeartbeats 3000000

/-- Integer vertex of x²+(B−A)x on the given closed interval. -/
def vertex (A B lo hi : ℕ) := max lo (min hi ((A-B)/2))

theorem minimum {A B lo hi p : ℕ} (al:lo≤p) (pu:p≤hi) :
    let v := vertex A B lo hi
    v*v+B*v+A*p≤p*p+B*p+A*v := by
  intro v
  by_cases l:p<v
  · have e:p+v+B≤A := by unfold v vertex at *;omega
    have mul:=Nat.mul_le_mul_right (v-p) e
    rw [Nat.mul_sub,Nat.mul_sub] at mul
    have plus:=Nat.mul_le_mul_left (p+v+B) l.le
    have plus':=Nat.mul_le_mul_left A l.le
    have h:(p+v+B)*v+A*p≤A*v+(p+v+B)*p:=by omega
    nlinarith only [h]
  by_cases r:v<p
  · have e:A≤p+v+B := by unfold v vertex at *;omega
    have mul:=Nat.mul_le_mul_right (p-v) e
    rw [Nat.mul_sub,Nat.mul_sub] at mul
    have plus:=Nat.mul_le_mul_left (p+v+B) r.le
    have plus':=Nat.mul_le_mul_left A r.le
    have h:A*p+(p+v+B)*v≤(p+v+B)*p+A*v:=by omega
    nlinarith only [h]
  rw [show p=v by omega]

/-- The two integer minima correspond to whether 1+rw−cp is positive.
In particular, no comparison with the real constant E²/(dL) is used. -/
def twoTests (E c r w B : ℕ) : Prop :=
  let q:=min E (r*w/c)
  let v:=vertex (E+c) B w q
  let z:=vertex E B (max w (q+1)) E
  (w≤q → (E+c)*v+B*w<1+r*w+v*v+B*v) ∧
  (q<E → E*z+B*w<z*z+B*z)

instance (E c r w B : ℕ) : Decidable (twoTests E c r w B) := by
  unfold twoTests
  dsimp only
  infer_instance

theorem exactTwo {E c r w B : ℕ} (cp:0<c) (we:w≤E) :
    twoTests E c r w B ↔
      ∀ p:ℕ, w≤p → p≤E → p*(E-p)<1+r*w-c*p+B*(p-w) := by
  let q:=min E (r*w/c)
  let v:=vertex (E+c) B w q
  let z:=vertex E B (max w (q+1)) E
  have lin (p:ℕ) (a:w≤p) (b:p≤E) :
      p*(E-p)<1+r*w-c*p+B*(p-w) ↔
      (E*p+B*w < 1+r*w-c*p+p*p+B*p) := by
    have u:=Nat.mul_le_mul_left p b
    have g:=Nat.mul_le_mul_left B a
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm E p]
    omega
  have q1 (p:ℕ) (h:p≤q) : c*p≤r*w := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le cp).mp (le_trans h (min_le_right _ _))
  have q2 (p:ℕ) (b:p≤E) (h:q<p) : r*w<c*p := by
    rw [Nat.mul_comm c p,←Nat.div_lt_iff_lt_mul cp]
    unfold q at h
    omega
  constructor
  · rintro ⟨u,m⟩ p a b
    rw [lin p a b]
    by_cases live:p≤q
    · have ub:=u (by change w≤q;omega)
      change (E+c)*v+B*w<1+r*w+v*v+B*v at ub
      have vm:=minimum (A:=E+c) (B:=B) a live
      change v*v+B*v+(E+c)*p≤p*p+B*p+(E+c)*v at vm
      rw [Nat.add_mul E c p] at vm
      have := q1 p live
      omega
    have ub:=m (by change q<E;omega)
    change E*z+B*w<z*z+B*z at ub
    have zm:=minimum (A:=E) (B:=B) (show max w (q+1)≤p by omega) b
    change z*z+B*z+E*p≤p*p+B*p+E*z at zm
    omega
  intro good
  constructor
  · intro l
    change w≤q at l
    have qE:q≤E:=min_le_left _ _
    have a:w≤v:=le_max_left _ _
    have b:v≤q:=by unfold v vertex;omega
    have t:=(lin v a (b.trans qE)).mp (good v a (b.trans qE))
    have := q1 v b
    change (E+c)*v+B*w<1+r*w+v*v+B*v
    rw [Nat.add_mul]
    omega
  intro l
  change q<E at l
  have a:w≤z:=by unfold z vertex;omega
  have b:z≤E:=by unfold z vertex;omega
  have lt:q<z:=by unfold z vertex;omega
  have t:=(lin z a b).mp (good z a b)
  have := q2 z b lt
  change E*z+B*w<z*z+B*z
  omega

#print axioms exactTwo
end RectangularH3.V24U2
