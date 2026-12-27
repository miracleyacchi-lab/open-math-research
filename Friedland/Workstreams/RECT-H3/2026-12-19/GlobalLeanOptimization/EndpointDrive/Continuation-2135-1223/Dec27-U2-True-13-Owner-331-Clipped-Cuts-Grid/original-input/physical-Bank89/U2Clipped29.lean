import U2Integral29
open RectangularH3 RectangularH3.Gale RectangularH3.SharedSpine RectangularH3.PaperPencil RectangularH3.Backwards107
namespace RectangularH3.V24U2
set_option maxHeartbeats 2300000

/-- Integer quadratic minimum on either side of the natural subtraction.
Cut both intervals first, so the (49) and (50) comparisons use the same p. -/
def bounded (E c r w B lo hi : ℕ) : Prop :=
  let q:=r*w/c
  let v:=vertex (E+c) B lo (min q hi)
  let z:=vertex E B (max lo (q+1)) hi
  (lo≤min q hi → (E+c)*v+B*w<1+r*w+v*v+B*v) ∧
  (max lo (q+1)≤hi → E*z+B*w<z*z+B*z)

instance (E c r w B lo hi : ℕ) : Decidable (bounded E c r w B lo hi) := by
  unfold bounded
  dsimp only
  infer_instance

theorem bounded_sound {E c r w B lo hi p : ℕ} (cp:0<c) (wp:w≤p) (pe:p≤E)
    (h:bounded E c r w B lo hi) (a:lo≤p) (b:p≤hi) :
    p*(E-p)<1+r*w-c*p+B*(p-w) := by
  let q:=r*w/c
  let v:=vertex (E+c) B lo (min q hi)
  let z:=vertex E B (max lo (q+1)) hi
  have u:=Nat.mul_le_mul_left p pe
  have g:=Nat.mul_le_mul_left B wp
  rw [Nat.mul_sub p E p,Nat.mul_sub B p w,Nat.mul_comm p E]
  rw [Nat.mul_comm p E] at u
  by_cases live:p≤q
  · have ub:=h.1 (by change lo≤min q hi;omega)
    change (E+c)*v+B*w<1+r*w+v*v+B*v at ub
    have vm:=minimum (A:=E+c) (B:=B) a (le_min live b)
    change v*v+B*v+(E+c)*p≤p*p+B*p+(E+c)*v at vm
    rw [Nat.add_mul E c p] at vm
    have cost:c*p≤r*w:=by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le cp).mp live
    omega
  have ub:=h.2 (by change max lo (q+1)≤hi;omega)
  change E*z+B*w<z*z+B*z at ub
  have zm:=minimum (A:=E) (B:=B) (show max lo (q+1)≤p by omega) b
  change z*z+B*z+E*p≤p*p+B*p+E*z at zm
  omega

def cut (a L E c r k w:ℕ) : Prop :=
  if (k-1)+(a-1) ≤ w then
    let P:=w*(E+L-w)
    bounded E c r w (k*(L-w)) (max w ((1+r*w-P+(c-L-1))/(c-L))) (min E (P/L))
  else
    twoTests E c r w (k*(L-w-(k-1)))

instance (a L E c r k w:ℕ) : Decidable (cut a L E c r k w) := by
  unfold cut
  dsimp only
  infer_instance

/-- Exact lower and upper cuts from (49), including the inhomogeneous 1. -/
theorem clip {L E c r w p:ℕ} (lp:0<L) (lc:L<c) (wl:w≤L)
    (wp:w≤p) (pe:p≤E)
    (raw:1+r*w-c*p+(L-w)*(p-w)≤w*(E-p)) :
    let P:=w*(E+L-w)
    max w ((1+r*w-P+(c-L-1))/(c-L))≤p ∧ p≤min E (P/L) := by
  intro P
  have gain:1+r*w-c*p+L*p≤P := by
    have ls:=Nat.mul_le_mul_left L wp
    have es:=Nat.mul_le_mul_left w pe
    have ws:=Nat.mul_le_mul_left w wp
    have ss:=Nat.mul_le_mul_right (p-w) wl
    have hP:P+w*w=w*E+L*w:=by
      unfold P
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_add,Nat.mul_comm w L]
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub] at raw
    rw [Nat.mul_sub,Nat.mul_sub] at ss
    omega
  have pc:0<c-L:=by omega
  refine ⟨max_le wp ?_,le_min pe ?_⟩
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pc,Nat.succ_mul,Nat.mul_comm p (c-L),Nat.sub_mul]
    have :=Nat.mul_le_mul_right p lc.le
    omega
  · rw [Nat.le_div_iff_mul_le lp,Nat.mul_comm]
    omega

#print axioms clip
#print axioms bounded_sound
end RectangularH3.V24U2
