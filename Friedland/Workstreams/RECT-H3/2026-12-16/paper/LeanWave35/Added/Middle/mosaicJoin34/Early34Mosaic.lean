import WideThird35
import WidePencilLift35
import WideMatrixTail30
import SplitGridBridge26

/-! Actual complementary arms for unequal third-axis tiles.
All tiles use the same global rank R. The terminal is permitted to
have fewer initial owners than R, but never more. -/
namespace RectangularH3.Middle34
open Wide29 Split26

variable {a b c R q p u v y w : ℕ}

/-- p owners at a slice of q third-axis coordinates; exactly R-p outside
labels. A tile only has to realize the chart when its owners fit R. -/
def Fits (a b R q p : ℕ) : Prop := p≤R → RectangularH3.Wide29.Piece a q b R p

theorem Fits.empty (a b R : ℕ) : Fits a b R 0 0 := by
  intro _
  exact realized_bc (emptyC ..)

theorem Fits.add (h : Fits a b R q p) (g : Fits a b R u v) :
    Fits a b R (q+u) (p+v) := by
  intro hr
  exact (h (by omega)).add (g (by omega)) hr

theorem Fits.copies (h : Fits a b R q p) (n : ℕ) :
    Fits a b R (q*n) (p*n) := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.mul_zero];exact Fits.empty a b R
  | succ n ih => rw [Nat.mul_succ,Nat.mul_succ];exact ih.add h

/-- The unused labels upgrade their existing arms to true owners. -/
theorem Fits.grid (h : Fits a b R c p) (hr : p≤R) : GridSpan a b c R :=
  Boundary.Matching.swap_last (grid_of_realized ((h hr).close hr))

theorem matrix_cell (hp : p≤a) (hw : p+(a-p)*(b-p)≤R) : Fits a b R 1 p :=
  fun _ => RectangularH3.Wide29.Piece.matrix hp hw

/-- No same-density condition on the remaining tiles is used. The common
rank pays the outside arms. Extend to b itself, not the maximal tail;
this is needed to combine tiles with different capacities. -/
theorem anchor_cell (hq : 0<q) (hqa : q≤a) (hp : q≤p) (hD : q≤q*a-p)
    (hw : w≤b) (he : (q*a-p)*w=p*(a-2)+q*(p+y))
    (g : NatRealized a q w p 0 y 0) (hc : (q*a-p)*b≤p*(a-2)+q*R) :
    Fits a b R q p := by
  intro _
  let D := q*a-p
  have hy : p+y≤R := by
    have h := (Nat.mul_le_mul_left (q*a-p) hw).trans hc
    rw [he] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) hq
  have hu : D*(b-w)≤q*(R-(p+y)) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    unfold D
    omega
  have hd : D+p=a*q := by rw [Nat.mul_comm a q];unfold D;omega
  have z := Poles.arm_band hq hqa hD hd hp hu
  have k := realized_nat_split a q w (b-w) p 0 0 0 y (R-(p+y)) 0 g
    (by rw [Nat.zero_add];exact z)
  rw [Nat.add_sub_of_le hw,show y+(R-(p+y))=R-p by omega,Nat.add_zero] at k
  exact k

theorem pencil_cell (ha : a≤b) (hp : 3≤p) (ho : p%2≠0) (hl : p<a)
    (hc : (2*a-p)*b≤p*(a-2)+2*R) : Fits a b R 2 p := by
  obtain ⟨w,y,hw,he,g⟩ := pencil_anchor hp ho hl
  exact anchor_cell (by decide) (by omega) (by omega) (by omega) (hw.trans ha) he g hc

theorem quarter_cell (ha : 13≤a) (hp : 5≤p) (hu : p≤47) (ho : p%2≠0)
    (hl : p<2*a) (hb : p+9≤2*b)
    (hc : (4*a-p)*b≤p*(a-2)+4*R) : Fits a b R 4 p := by
  obtain ⟨w,y,hw,he,g⟩ := quarter_anchor ha hp hu ho hl
  exact anchor_cell (by decide) (by omega) (by omega) (by omega)
    (by omega : w≤b) he g hc

#print axioms Fits.add
#print axioms Fits.grid
#print axioms anchor_cell
#print axioms pencil_cell
#print axioms quarter_cell
end RectangularH3.Middle34

/-! A common rank across arbitrarily many unequal-height cells.
These are actual spans: no declaration infers a marked chart from
a scalar inequality without an explicit anchor witness. -/
namespace RectangularH3.Middle34
open Wide29 Split26
variable {a b c R q u p v n m : ℕ}

theorem ternary_cell (ha : 13≤a) (hp : 4≤p) (hu : p≤35) (ho : p%3≠0)
    (hl : 2*p<3*a) (hb : 2*p+10≤3*b)
    (hc : (3*a-p)*b≤p*(a-2)+3*R) : Fits a b R 3 p := by
  obtain ⟨w,y,hw,he,g⟩ := ternary_anchor ha hp hu ho hl
  exact anchor_cell (by decide) (by omega) (by omega) (by omega)
    (by omega : w≤b) he g hc

/-- Local input is just a list of integer tests. Width one retains
its real matrix loss, not the looser capacity of a generic owner. -/
def Allowed (a b R q p : ℕ) : Prop :=
  (q=1 ∧ p≤a ∧ p+(a-p)*(b-p)≤R) ∨
  ((q*a-p)*b≤p*(a-2)+q*R ∧
    ((q=2 ∧ a≤b ∧ 3≤p ∧ p%2≠0 ∧ p<a) ∨
     (q=3 ∧ 13≤a ∧ 4≤p ∧ p≤35 ∧ p%3≠0 ∧ 2*p<3*a ∧ 2*p+10≤3*b) ∨
     (q=4 ∧ 13≤a ∧ 5≤p ∧ p≤47 ∧ p%2≠0 ∧ p<2*a ∧ p+9≤2*b)))

instance (a b R q p : ℕ) : Decidable (Allowed a b R q p) := by
  unfold Allowed
  infer_instance

theorem Allowed.fits (h : Allowed a b R q p) : Fits a b R q p := by
  rcases h with ⟨rfl,hp,hw⟩ | ⟨hc,h⟩
  · exact matrix_cell hp hw
  rcases h with ⟨rfl,ha,hp,ho,hl⟩ | ⟨rfl,ha,hp,hu,ho,hl,hb⟩ |
    ⟨rfl,ha,hp,hu,ho,hl,hb⟩
  · exact pencil_cell ha hp ho hl hc
  · exact ternary_cell ha hp hu ho hl hb hc
  · exact quarter_cell ha hp hu ho hl hb hc

def Costed (a b R : ℕ) (x : ℕ × ℕ × ℕ) := Allowed a b R x.1 x.2.1

def Width (l : List (ℕ × ℕ × ℕ)) := (l.map (fun x => x.1*x.2.2)).sum
def Owners (l : List (ℕ × ℕ × ℕ)) := (l.map (fun x => x.2.1*x.2.2)).sum

theorem lots_fit (l : List (ℕ × ℕ × ℕ)) (h : ∀ x ∈ l, Costed a b R x) :
    Fits a b R (Width l) (Owners l) := by
  induction l with
  | nil => exact Fits.empty a b R
  | cons x l ih =>
    have hh : Allowed a b R x.1 x.2.1 := h x (by simp)
    have hg := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [Width,Owners,List.map_cons,List.sum_cons] using
      (hh.fits.copies x.2.2).add hg

theorem lots_grid (l : List (ℕ × ℕ × ℕ)) (h : ∀ x ∈ l, Costed a b R x)
    (hw : Width l=c) (hr : Owners l≤R) : GridSpan a b c R := by
  rw [←hw]
  exact (lots_fit l h).grid hr

theorem two_grid (h : Allowed a b R q p) (g : Allowed a b R u v)
    (hw : q*n+u*m=c) (hr : p*n+v*m≤R) : GridSpan a b c R := by
  rw [←hw]
  exact ((h.fits.copies n).add (g.fits.copies m)).grid hr

/-- Two different reduced heights; neither is the global density 139/111. -/
theorem mixed_endpoint : GridSpan 13 13 111 139 :=
  two_grid (q:=3) (p:=4) (n:=1) (u:=4) (v:=5) (m:=27)
    (by decide +kernel) (by decide +kernel) rfl (by decide)

/-- Width-one matrix plus thirty-two ternary tiles, one unused owner. -/
theorem mixed_slack : GridSpan 13 16 97 163 :=
  two_grid (q:=1) (p:=2) (n:=1) (u:=3) (v:=5) (m:=32)
    (by decide +kernel) (by decide +kernel) rfl (by decide)

#print axioms Allowed.fits
#print axioms lots_grid
#print axioms mixed_endpoint
#print axioms mixed_slack
end RectangularH3.Middle34

/-! A fixed-size candidate search. Optimality of the menu is not needed:
every accepted candidate is expanded into the actual complementary charts. -/
namespace RectangularH3.Middle34
variable {a b c R q u m : ℕ}

/-- For q = 2,3,4 raise the volume charge by 1 if the anchor would
have a non-reduced slope; width one is charged the matrix loss.
The arithmetic is never used instead of the explicit Allowed check. -/
def charge (a b R q : ℕ) : ℕ :=
  let p := (q*(a*b-R)+(L a b-1))/L a b
  if q=1 then
    if p+(a-p)*(b-p)≤R then p else p+1
  else if q=3 then
    if p%3=0 then p+1 else p
  else if p%2=0 then p+1 else p

def Ticket (a b c R q u m : ℕ) : Prop :=
  let p := charge a b R q
  let v := charge a b R u
  let n := (c-u*m)/q
  q*n+u*m=c ∧ p*n+v*m≤R ∧ Allowed a b R q p ∧ Allowed a b R u v

instance (a b c R q u m : ℕ) : Decidable (Ticket a b c R q u m) := by
  unfold Ticket
  infer_instance

theorem Ticket.grid (h : Ticket a b c R q u m) : GridSpan a b c R := by
  obtain ⟨hw,hr,hq,hu⟩ := h
  exact two_grid hq hu hw hr

def Mosaic (a b c R : ℕ) : Prop :=
  ∃ q ∈ [1,2,3,4], ∃ u ∈ [1,2,3,4], ∃ m ∈ [0,1,2,3], Ticket a b c R q u m

instance (a b c R : ℕ) : Decidable (Mosaic a b c R) := by
  unfold Mosaic
  infer_instance

theorem Mosaic.grid (h : Mosaic a b c R) : GridSpan a b c R := by
  obtain ⟨q,_,u,_,m,_,hw⟩ := h
  exact hw.grid

/-- Check the exact critical rank and the finite search on a mixed
ternary/quarter example, distinct from an exact denominator test. -/
theorem menu_demo :
    ¬111∣3*expected 13 13 111 ∧ ¬111∣4*expected 13 13 111 ∧
    Mosaic 13 13 111 (expected 13 13 111) ∧
    GridSpan 13 13 111 (expected 13 13 111) := by
  have h : Mosaic 13 13 111 (expected 13 13 111) := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,h,h.grid⟩

#print axioms Ticket.grid
#print axioms Mosaic.grid
#print axioms menu_demo
end RectangularH3.Middle34
