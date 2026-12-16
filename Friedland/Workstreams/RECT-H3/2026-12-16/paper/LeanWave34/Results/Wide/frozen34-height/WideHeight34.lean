import WideCores34
import WideAnchors34

/-! Raise an exact core through arbitrary multiples of the block width.
The new layer is paid by the actual complementary A arms of the original
marked labels and by the sharp pure-arm theorem. -/
namespace RectangularH3.Wide29
open Split26
variable {a w q p y D k b n R : ℕ}

theorem raise_height (hq : 0<q) (hw : q≤w) (hp : q≤p) (hd : D+p=w*q)
    (hD : q≤D) (g : NatRealized a q w p 0 y 0) (k : ℕ) :
    NatRealized (a+q*k) q w p 0 (y+D*k) 0 := by
  have h : NatRealized w q (q*k) 0 0 (D*k) p :=
    Poles.arm_band hq hw hD hd hp (by apply le_of_eq;ring)
  have h₁ : NatRealized q w (q*k) 0 (D*k) 0 p := realized_ab h
  have H := realized_nat_split q w a (q*k) p 0 y (D*k) 0 0 0
    (realized_bc (realized_ab g)) (by rw [Nat.zero_add];exact h₁)
  exact realized_ab (realized_bc H)

/-- The exact budget identity is invariant under the height lift. -/
theorem lifted_cost (ha : 2≤a) (hp : p≤q*a) (hd : D+p=w*q)
    (he : (q*a-p)*w=p*(a-2)+q*(p+y)) (k : ℕ) :
    (q*(a+q*k)-p)*w=p*(a+q*k-2)+q*(p+(y+D*k)) := by
  have h : q*(a+q*k)-p=(q*a-p)+q*(q*k) := by rw [Nat.mul_add];omega
  have hx : q*(q*k)*w = q*((D+p)*k) := by rw [hd];ring
  rw [h,Nat.add_mul,he,hx,show a+q*k-2=a-2+q*k by omega]
  ring

/-- The 88 initial split trees are indexed by the low odd numerator
and the first axis modulo four, not by an upper bound on a. -/
theorem quarter_anchor (ha : 13≤a) (hp : 5≤p) (hu : p≤47) (ho : p%2≠0)
    (hl : p<2*a) :
    ∃ w y : ℕ, 2*w≤p+9 ∧ (4*a-p)*w=p*(a-2)+4*(p+y) ∧
      NatRealized a 4 w p 0 y 0 := by
  obtain ⟨i,w,y,h,g⟩ := Anchor.supplies hp hu ho (Nat.mod_lt a (by decide : 0<4))
  obtain ⟨hi,hr,ht,hw,hb,hp',he,hf⟩ := h
  have hle : i≤a := by omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, a=i+4*k := ⟨(a-i)/4,by omega⟩
  let D := w*4-p
  have hd : D+p=w*4 := by unfold D;omega
  have hD : 4≤D := by unfold D;omega
  have G := raise_height (by decide : 0<4) hw (by omega) hd hD
    (route_sound small_realized g) k
  have J := lifted_cost hi hf hd he k
  rw [←hk] at G J
  exact ⟨w,y+D*k,hb,J,G⟩

/-- The target B-width after transposition pays the anchor directly;
there is no minimum n, no family of unproved seed inputs and no
assumption that the original width reaches 65. -/
theorem anchor_block (ha : 13≤a) (hp : 5≤p) (hu : p≤47) (ho : p%2≠0)
    (hl : p<2*a) (hb : p+9≤2*b)
    (hc : (4*a-p)*b≤p*(a-2)+4*R) :
    Core a 4 p R 1 := by
  obtain ⟨w,y,hb',he,g⟩ := quarter_anchor ha hp hu ho hl
  have H := (Nat.mul_le_mul_left (4*a-p) (show w≤b by omega)).trans hc
  rw [he] at H
  refine ⟨w,y,by omega,?_,?_⟩
  · rwa [Nat.mul_one]
  · simpa only [Nat.mul_one] using g

theorem anchor_grid (ha : 13≤a) (hp : 5≤p) (hu : p≤47) (ho : p%2≠0)
    (hl : p<2*a) (hb : p+9≤2*b)
    (hc : (4*a-p)*b≤p*(a-2)+4*(p*n)) :
    GridSpan a (4*n) b (p*n) := by
  have g := (anchor_block ha hp hu ho hl hb hc).extend
    (by decide) (by omega) (by omega) (by omega)
  have G := block_repeat g n (by rw [Nat.one_mul])
  rw [Nat.one_mul] at G
  unfold Block at G
  rw [Nat.sub_self] at G
  have ht : b≤tailCap a 4 p (p*n) :=
    (Nat.le_div_iff_mul_le (by omega : 0<4*a-p)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last ht (complex_of_grid (grid_of_realized G)))

#print axioms raise_height
#print axioms lifted_cost
#print axioms quarter_anchor
#print axioms anchor_block
#print axioms anchor_grid
end RectangularH3.Wide29
