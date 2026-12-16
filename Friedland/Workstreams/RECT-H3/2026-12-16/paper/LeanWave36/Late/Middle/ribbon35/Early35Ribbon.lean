import Early34Mosaic
import Early35Unit
import WideSparse33
import WideHeight34

/-!
# Varying denominators from a three-row anchor

For p=q+s, split the (q−1)-axis into s+1 balanced parts w.
The number of genuine owners assigned to a part is q−s*w.
The pure residual is constructed from a transposed sparse chart.
This is the d=1 ribbon; the chart after adding q rows at a time
has its own independently checked height and cost identities.
-/
namespace RectangularH3.Middle35.Ribbon
open Wide29 Split26
variable {q s n m w v r y : ℕ}

/-- Record the total third width, owner and auxiliary-arm balances. The
geometric field is required whenever the assigned owners fit the whole. -/
def Strip (q s n w : ℕ) : Prop :=
  ∃ r y : ℕ, r+s*w=q*n ∧ y+r+n=2*w ∧
    (r≤q+s → NatRealized 3 q w r 0 y (q+s-r))

theorem Strip.empty (q s : ℕ) : Strip q s 0 0 :=
  ⟨0,0,by simp,by simp,fun _ => emptyC ..⟩

theorem Strip.add (h : Strip q s n w) (g : Strip q s m v) :
    Strip q s (n+m) (w+v) := by
  obtain ⟨r,y,h₁,h₂,H⟩ := h
  obtain ⟨t,z,g₁,g₂,G⟩ := g
  refine ⟨r+t,y+z,?_,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_add];omega
  · omega
  intro hr
  apply realized_nat_split 3 q w v r t 0 0 y z (q+s-(r+t))
  · rw [show q+s-(r+t)+t=q+s-r by omega]
    exact H (by omega)
  · rw [show q+s-(r+t)+r=q+s-t by omega]
    exact G (by omega)

theorem Strip.times (h : Strip q s 1 w) (k : ℕ) : Strip q s k (w*k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact Strip.empty q s
  | succ k ih => rw [Nat.mul_succ]; exact ih.add h

theorem strip_one (hw : 0<w) (h₀ : s*w≤q) (h₁ : q+1≤(s+2)*w) :
    Strip q s 1 w := by
  let r := q-s*w
  have hr : r+s*w=q := Nat.sub_add_cancel h₀
  rw [Nat.add_mul] at h₁
  let y := 2*w-(r+1)
  have hy : y+r+1=2*w := by unfold y;omega
  refine ⟨r,y,by rwa [Nat.mul_one],hy,?_⟩
  intro _
  have h : NatRealized 3 w w 0 0 (w+1) (2*w-1) :=
    Poles.sparse_pure hw (by decide : 1+2≤3) (by omega)
      (by rw [Nat.mul_comm])
  have g : NatRealized 3 (s*w) w 0 0 (y+r) (q+s-r) := by
    have f := pure_cross (realized_bc h) s
    rw [Nat.mul_comm w s,Nat.mul_comm (w+1) s,Nat.mul_add,Nat.mul_one] at f
    rwa [show y+r=2*w-1 by omega,show q+s-r=s*w+s by omega]
  have c := marked_layer (by decide : 1≤3)
    (by omega : y+r=(3-1)*(w-1)+1) g
  rwa [hr] at c

theorem ribbon_widths {i j : ℕ} (hs : s+2≤q-1)
    (hv : 0<v) (hw : s*(v+1)≤q) (hl : q+1≤(s+2)*v)
    (hn : i+j=s+1) (he : v*i+(v+1)*j=q-1) :
    ∃ y : ℕ, y+2*s+3=q ∧ NatRealized 3 q (q-1) (q+s) 0 y 0 := by
  have f := strip_one hv ((Nat.mul_le_mul_left s (show v≤v+1 by omega)).trans hw) hl
  have g := strip_one (by omega : 0<v+1) hw
    (hl.trans (Nat.mul_le_mul_left _ (by omega)))
  have h := (f.times i).add (g.times j)
  rw [hn,he] at h
  obtain ⟨r,y,hr,hy,H⟩ := h
  rw [Nat.mul_succ,Nat.mul_comm q s] at hr
  have hq : s*(q-1)+s=s*q := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hr' : r=q+s := by omega
  subst r
  refine ⟨y,by omega,?_⟩
  have h' := H le_rfl
  rwa [Nat.sub_self] at h'

/-- Balanced widths exist without any integrality assumption on (q−1)/(s+1). -/
theorem ribbon_core (h : (s+1)*(s+2)+1≤q) :
    ∃ y : ℕ, y+2*s+3=q ∧ NatRealized 3 q (q-1) (q+s) 0 y 0 := by
  let v := (q-1)/(s+1)
  let j := (q-1)%(s+1)
  have hj : j<s+1 := Nat.mod_lt _ (by omega)
  have hv : s+2≤v := (Nat.le_div_iff_mul_le (by omega : 0<s+1)).mpr
    (by rw [Nat.mul_comm];omega)
  have hq : j+(s+1)*v=q-1 := Nat.mod_add_div _ _
  rw [Nat.add_mul,Nat.one_mul] at hq
  have hvq : s+2≤q-1 := by omega
  refine ribbon_widths (i:=s+1-j) (j:=j) hvq (by omega : 0<v) ?_ ?_ (by omega) ?_
  · rw [Nat.mul_succ];omega
  · rw [Nat.add_mul];omega
  · rw [Nat.add_mul (v) 1 j,Nat.one_mul,←Nat.add_assoc,←Nat.mul_add,
      Nat.sub_add_cancel hj.le,Nat.mul_succ,Nat.mul_comm v s]
    omega

#print axioms strip_one
#print axioms ribbon_widths
#print axioms ribbon_core
end RectangularH3.Middle35.Ribbon

namespace RectangularH3.Middle35.Ribbon
open Wide29 Split26 Middle34
variable {q s a b R y c k : ℕ}

theorem raise_narrow {w p D : ℕ} (hq : 0<q) (hs : s+2≤w)
    (hp : q+s=p) (hd : D+p=w*q) (g : NatRealized a q w p 0 y 0) (k : ℕ) :
    NatRealized (a+q*k) q w p 0 (y+D*k) 0 := by
  have f : NatRealized w q q 0 0 p D :=
    Poles.sparse_pure hq hs (by omega) (by rw [hp,Nat.mul_comm])
  have h : NatRealized q w (q*k) 0 (D*k) 0 p :=
    realized_ab (realized_bc (pure_cross f k))
  have H := realized_nat_split q w a (q*k) p 0 y (D*k) 0 0 0
    (realized_bc (realized_ab g)) (by rw [Nat.zero_add];exact h)
  exact realized_ab (realized_bc H)

theorem three_cost (h : y+2*s+3=q) :
    (q*3-(q+s))*(q-1)=(q+s)*(3-2)+q*(q+s+y) := by
  let d := q*3-(q+s)
  have hd : d=q+s+y+3 := by unfold d;omega
  have e : d*(q-1)+d=q*(q+s+y)+q*3 := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),
      Nat.mul_comm d q,hd,Nat.mul_add q (q+s+y) 3]
  change d*(q-1)=_
  omega

theorem raised (h : (s+1)*(s+2)+1≤q) (k : ℕ) :
    let a := 3+q*k
    ∃ y, (q*a-(q+s))*(q-1)=(q+s)*(a-2)+q*((q+s)+y) ∧
      NatRealized a q (q-1) (q+s) 0 y 0 := by
  obtain ⟨y,hy,g⟩ := ribbon_core h
  have hw : s+2≤q-1 := by omega
  have hq : 0<q := by omega
  let D := (q-1)*q-(q+s)
  have hd : D+(q+s)=(q-1)*q := by
    apply Nat.sub_add_cancel
    have hz := Nat.mul_le_mul_right q (show 2≤q-1 by omega)
    omega
  exact ⟨y+D*k,lifted_cost (by decide : 2≤3) (by omega) hd (three_cost hy) k,
    raise_narrow hq hw rfl hd g k⟩

theorem cell (h : (s+1)*(s+2)+1≤q) (hk : a=3+q*k)
    (ha : q≤a) (hb : q-1≤b)
    (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*R) : Fits a b R q (q+s) := by
  obtain ⟨y,he,g⟩ := raised h k
  rw [←hk] at he g
  have hs : s+2≤q-1 := by
    have := Nat.le_mul_of_pos_left (s+2) (show 0<s+1 by omega)
    omega
  have hd : q≤q*a-(q+s) := by
    have := Nat.mul_le_mul_left q (show 3≤a by omega)
    omega
  exact anchor_cell (by omega) ha (by omega) hd hb he g hc

/-- n equal cells, possibly with spare full marks. No divisibility of R. -/
theorem grid {n : ℕ} (h : (s+1)*(s+2)+1≤q) (hk : a=3+q*k)
    (ha : q≤a) (hb : q-1≤b)
    (hc : (q*a-(q+s))*b≤(q+s)*(a-2)+q*R)
    (hw : c=q*n) (hr : (q+s)*n≤R) : GridSpan a b c R := by
  rw [hw]
  exact ((cell h hk ha hb hc).copies n).grid hr

/-- Forty-one height-ten cells, eleven owners each, and one remaining
owner upgraded to give the exact original rank. -/
theorem ten_sample : GridSpan 13 39 410 (expected 13 39 410) := by
  rw [show expected 13 39 410=452 by decide +kernel]
  exact grid (q:=10) (s:=1) (k:=1) (n:=41)
    (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide)

#print axioms raise_narrow
#print axioms raised
#print axioms cell
#print axioms grid
#print axioms ten_sample
end RectangularH3.Middle35.Ribbon
