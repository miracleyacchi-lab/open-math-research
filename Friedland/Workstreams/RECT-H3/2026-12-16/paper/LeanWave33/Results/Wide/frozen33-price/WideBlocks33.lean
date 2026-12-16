import WideSparse33
import WideCost33
import WideMatrixTail30
import SplitGridBridge26

/-! Quotas for a partition of the B-axis. Each block is a genuine
tangent chart and pays precisely one B-arm per outside mark. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c R t u p v w d k : ℕ}

/-- The matrix chart also works when the requested third axis is
shorter than the number of available marks. -/
theorem matrix_prefix (ha : 1≤a) (hm : 1+(a-1)*(t-1)≤p) (h : c≤p) :
    NatRealized a t c p 0 0 0 := by
  have H : Piece a 1 t p 1 := Piece.matrix ha hm
  have hc : 1*c≤p := by rwa [Nat.one_mul]
  exact realized_bc ((H.copies c hc).close hc)

/-- A local block of width t saves u marks compared to the a−1 per
column matrix construction. -/
theorem quota_block (hc : c<R) (hu : u+2≤a) (hp : p+u=(a-1)*t)
    (hr : p≤R) (h : price a c R u≤t) : Piece a t c R p := by
  by_cases ht : t=0
  · subst t
    rw [Nat.mul_zero] at hp
    rw [show p=0 by omega]
    exact realized_bc (emptyC ..)
  obtain ⟨hm,hD⟩ := matrix_affordable (by omega) hu hp
  by_cases hcp : c≤p
  · exact moreY (matrix_prefix (by omega) hm hcp) (Nat.zero_le _)
  have hf : (t+u)*(c-p)≤t*(R-p) := by
    have hs := (price_iff hc hp).mp h
    have hr' := Nat.mul_le_mul_left t hr
    rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul t u p]
    omega
  have G := Poles.sparse_pure (by omega) hu hD hf
  have J := realized_nat_split a t p (c-p) p 0 0 0 0 (R-p) 0
    (matrix_prefix (by omega) hm le_rfl) (by rw [Nat.zero_add];exact G)
  simpa only [Piece,Nat.add_zero,Nat.zero_add,Nat.add_sub_of_le (show p≤c by omega)] using J

/-- A paid block is composable even at zero width or multiplicity;
the witness is a property of the actual tangent span. -/
def Paid (a c R t u : ℕ) : Prop :=
  u≤(a-1)*t ∧ ∀ p : ℕ, p+u=(a-1)*t → p≤R → Piece a t c R p

theorem Paid.single (hc : c<R) (hu : u+2≤a) (h : price a c R u≤t) :
    Paid a c R t u := ⟨charge_affordable hc hu h,fun _ hp hr => quota_block hc hu hp hr h⟩

theorem Paid.add (P : Paid a c R t u) (Q : Paid a c R w v) :
    Paid a c R (t+w) (u+v) := by
  obtain ⟨h₁,g⟩ := P
  obtain ⟨h₂,h⟩ := Q
  unfold Paid
  rw [Nat.mul_add]
  refine ⟨by omega,?_⟩
  intro p hp hr
  let s := (a-1)*t-u
  let r := (a-1)*w-v
  have hx : s+u=(a-1)*t := Nat.sub_add_cancel h₁
  have hy : r+v=(a-1)*w := Nat.sub_add_cancel h₂
  rw [show p=s+r by omega]
  exact (g s hx (by omega)).add (h r hy (by omega)) (by omega)

theorem Paid.repeat (P : Paid a c R t u) (k : ℕ) :
    Paid a c R (t*k) (u*k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero]
    refine ⟨Nat.zero_le _,?_⟩
    intro p hp _
    rw [Nat.mul_zero] at hp
    rw [show p=0 by omega]
    exact realized_bc (emptyC ..)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.add P

theorem Paid.complete (H : Strict a b c)
    (P : Paid a c (expected a b c) t (deficit a b c-b)) (h : t≤b) :
    SpanAt a b c := by
  have ha := H.first
  have hc := (ceiling_bounds H).1
  have Q : Paid a c (expected a b c) (b-t) 0 :=
    Paid.single hc (by omega) (by rw [zero_price a hc];omega)
  have S := P.add Q
  rw [Nat.add_sub_of_le h,Nat.add_zero] at S
  have J := S.2 _ (layer_owners H).2 le_rfl
  exact complex_of_grid (grid_of_realized (J.close le_rfl))

#print axioms matrix_prefix
#print axioms quota_block
#print axioms Paid.single
#print axioms Paid.add
#print axioms Paid.repeat
#print axioms Paid.complete
end RectangularH3.Wide29
