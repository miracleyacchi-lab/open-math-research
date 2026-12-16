import Early38SplitPrice
import WideThird35
import WideInteger37
import Plateau
/-! Four nominal price denominators. The bounded ternary and
quaternary seed numerators are explicit here: the proof does not
extrapolate the finite seed tables. -/
namespace RectangularH3.Middle38.SplitPrice
open Split26 Wide29 Wide29.Tickets
variable {a w q p T : ℕ}

def RateOK (a w q p T : ℕ) : Prop :=
  (q=1 ∧ p=1 ∧ 1+(a-1)*(w-1)≤T) ∨
  (q*a*w+2*p≤p*(a+w)+q*T ∧
    ((q=2 ∧ 3≤p ∧ p%2≠0 ∧ p<a ∧ p<w) ∨
     (q=3 ∧ 4≤p ∧ p≤35 ∧ p%3≠0 ∧ 13≤a ∧ 2*p<3*a ∧ 2*p+10≤3*w) ∨
     (q=4 ∧ 5≤p ∧ p≤47 ∧ p%2≠0 ∧ 13≤a ∧ p<2*a ∧ p+9≤2*w)))

instance (a w q p T : ℕ) : Decidable (RateOK a w q p T) := by
  unfold RateOK;infer_instance

theorem RateOK.piece (h : RateOK a w q p T) (ha : 3≤a) :
    Wide29.Piece a q w T p := by
  rcases h with ⟨rfl,rfl,hT⟩|⟨he,hp⟩
  · exact Wide29.Piece.matrix (by omega) hT
  rcases hp with ⟨rfl,h₁,h₂,h₃,h₄⟩|⟨rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩|⟨rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact half h₁ h₂ h₃ h₄ he
  · obtain ⟨u,y,hu,hg,g⟩ := ternary_anchor h₄ h₁ h₂ h₃ h₅
    exact seeded ha (by decide) (by omega) (by omega) (by omega : u≤w)
      ⟨y,by simpa only [Nat.mul_one] using hg,by simpa only [Nat.mul_one] using g⟩ he
  obtain ⟨u,y,hu,hg,g⟩ := quarter_anchor h₄ h₁ h₂ h₃ h₅
  exact seeded ha (by decide) (by omega) (by omega) (by omega : u≤w)
    ⟨y,by simpa only [Nat.mul_one] using hg,by simpa only [Nat.mul_one] using g⟩ he

structure Tile where
  w : ℕ
  q : ℕ
  p : ℕ
  k : ℕ
  T : ℕ
  count : ℕ

def Tile.r (t : Tile) := t.k*t.p

def Mark (a : ℕ) (t : Tile) :=
  RateOK a t.w t.q t.p t.T ∨
  (t.q=1 ∧ 2≤t.p ∧ 2*t.p≤a ∧ 2*t.p≤t.w ∧ t.k≠1 ∧
    (t.k%2=0 ∨ 2*t.p<a ∨ 2*t.p<t.w) ∧
    (a-t.p)*t.w≤t.p*(a-2)+t.T)

instance (a : ℕ) (t : Tile) : Decidable (Mark a t) := by
  unfold Mark;infer_instance

theorem Mark.actual {t : Tile} (h : Mark a t) (ha : 3≤a) (ht : t.r≤t.T) :
    Wide29.Piece a (t.k*t.q) t.w t.T t.r := by
  rcases h with h|⟨hq,hp,h₁,h₂,h₃,h₄,h₅⟩
  · exact repeat_piece (h.piece ha) t.k ht
  unfold Tile.r at ht ⊢
  rw [hq,Nat.mul_one,Nat.mul_comm t.k t.p]
  exact IntegerPane.paid hp h₁ h₂ h₃ h₄ (by rwa [Nat.mul_comm]) h₅

def Sound (a Q P : ℕ) (t : Tile) :=
  let m := Q-t.k*t.q
  let z := P-t.r
  Mark a t ∧ t.k*t.q≤Q ∧ t.r≤t.T ∧ m≤z ∧
    t.w≤t.T ∧ a*m*t.w≤m*t.T+t.w*z

instance (a Q P : ℕ) (t : Tile) : Decidable (Sound a Q P t) := by
  unfold Sound;infer_instance

theorem Sound.valid {Q P : ℕ} {t : Tile} (f : Sound a Q P t) (ha : 3≤a) :
    Band a Q P t.w t.T t.r t.r := by
  obtain ⟨x,hq,ht,hy,hw,hc⟩ := f
  have H := stagger (k:=1) (Q:=Q) (P:=P) ha (x.actual ha ht)
    (by simpa only [Nat.one_mul] using hq)
    (by simpa only [Nat.one_mul] using ht)
    (by simpa only [Nat.one_mul] using hy) hw
    (by simpa only [Nat.one_mul] using hc)
  simpa only [Nat.one_mul] using H

def amount (l : List Tile) (f : Tile → ℕ) := (l.map fun t => t.count*f t).sum

theorem board {Q P : ℕ} {l : List Tile} (ha : 3≤a)
    (ok : l.all (fun t => decide (Sound a Q P t))=true) :
    Band a Q P (amount l Tile.w) (amount l Tile.T) (amount l Tile.r) (amount l Tile.r) := by
  induction l with
  | nil => exact Band.zero ..
  | cons t l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa only [amount,List.map_cons,List.sum_cons] using
      ((ok.1.valid ha).times t.count).add (ih ok.2)

#print axioms RateOK.piece
#print axioms Mark.actual
#print axioms Sound.valid
#print axioms board
end RectangularH3.Middle38.SplitPrice

/-! The marked board and a single variable-width tail share the same
external fee R. The heights and the real owner counts of each accepted
plan are then added using the true geometric open-chart split. -/
namespace RectangularH3.Middle38.SplitPrice
open Wide29 Wide29.Tickets Split26

structure Chart where
  q : ℕ
  p : ℕ
  count : ℕ
  tiles : List Tile

variable {a b R c : ℕ} {z : Chart}

def Ready (a b R : ℕ) (z : Chart) : Prop :=
  let w := amount z.tiles Tile.w
  let T := amount z.tiles Tile.T
  let q := z.q
  let p := z.p
  3≤a ∧ 1≤q ∧ q≤p ∧ z.tiles.all (fun x => decide (Sound a q p x))=true ∧
  amount z.tiles Tile.r=p ∧ w≤b ∧ T≤R ∧ b-w≤R-T ∧
    a*q*(b-w)≤q*(R-T)+(b-w)*p

instance (a b R : ℕ) (z : Chart) : Decidable (Ready a b R z) := by
  unfold Ready;infer_instance

theorem Ready.piece (h : Ready a b R z) : Wide29.Piece a z.q b R z.p := by
  obtain ⟨ha,hq,hp,hg,hl,hw,ht,he,hc⟩ := h
  have H := board ha hg
  let w := amount z.tiles Tile.w
  let T := amount z.tiles Tile.T
  have F : Band a z.q z.p (b-w) (R-T) 0 0 := by
    refine ⟨le_rfl, Nat.zero_le _,?_⟩
    intro i _ hi _
    rw [Nat.eq_zero_of_le_zero hi,Nat.sub_zero,Nat.sub_zero]
    exact Poles.total_arm ha hq hp he hc
  have K := H.add F
  unfold w T at K
  rw [Nat.add_sub_of_le hw,Nat.add_sub_of_le ht,Nat.add_zero,hl] at K
  exact K.finish le_rfl le_rfl le_rfl

def Both (a b R : ℕ) (z : Chart) := Ready a b R z ∨ Ready b a R z

instance (a b R : ℕ) (z : Chart) : Decidable (Both a b R z) := by
  unfold Both;infer_instance

theorem Both.piece (h : Both a b R z) : Wide29.Piece a z.q b R z.p := by
  rcases h with h|h
  · exact h.piece
  exact realized_ab (realized_bc (realized_ab h.piece))

def addUp (l : List Chart) (f : Chart → ℕ) := (l.map fun z => z.count*f z).sum

theorem stack {l : List Chart}
    (h : l.all (fun z => decide (Both a b R z))=true)
    (hp : addUp l Chart.p≤R) :
    Wide29.Piece a (addUp l Chart.q) b R (addUp l Chart.p) := by
  induction l with
  | nil => exact realized_bc (emptyC ..)
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [addUp,List.map_cons,List.sum_cons] at hp ⊢
    have G := repeat_piece h.1.piece z.count ((Nat.le_add_right _ _).trans hp)
    exact G.add (ih h.2 ((Nat.le_add_left _ _).trans hp)) hp

theorem covered {l : List Chart}
    (h : l.all (fun z => decide (Both a b R z))=true)
    (hw : addUp l Chart.q=c) (hp : addUp l Chart.p≤R) :
    GridSpan a b c R := by
  rw [←hw]
  exact grid_of_realized (realized_bc ((stack h hp).close hp))

#print axioms Ready.piece
#print axioms Both.piece
#print axioms stack
#print axioms covered
end RectangularH3.Middle38.SplitPrice

/-! One row constructs the maximal geometric height of its entire
integer layer. The row predicate does not assume criticality or any
bound on the actual third axis. The generated list of (b,h) keys must
agree exactly with the independent rectangular index set for axis a. -/
namespace RectangularH3.Middle38.LayerScope
open SplitPrice

structure Row where
  b : ℕ
  h : ℕ
  plans : List Chart

def charge (a b h : ℕ) := b+(h+1)*(a-2)
def owner (a b h : ℕ) := a*b-charge a b h
def height (a b h : ℕ) := owner a b h * L a b / charge a b h

def Valid (a : ℕ) (x : Row) :=
  let R := owner a x.b x.h
  x.plans.all (fun z => decide (Both a x.b R z))=true ∧
    addUp x.plans Chart.q=height a x.b x.h ∧ addUp x.plans Chart.p≤R

instance (a : ℕ) (x : Row) : Decidable (Valid a x) := by
  unfold Valid;infer_instance

def demand (a : ℕ) : List (ℕ × ℕ) :=
  (List.range (65-a)).flatMap fun i =>
    let b := a+i
    (List.range (2*b/(a-2)-2)).map fun j => (b,j+2)

def key (x : Row) := (x.b,x.h)
def passed (a : ℕ) (l : List Row) := l.all fun x => decide (Valid a x)

def Complete (a : ℕ) : Prop :=
  ∃ l, passed a l=true ∧ l.map key=demand a

variable {a b c h : ℕ}

theorem hit (ha : 13≤a) (hb : a≤b) (hb' : b≤64) (hh : 2≤h)
    (ht : (h+1)*(a-2)≤2*b) : (b,h) ∈ demand a := by
  have H : h+1 ≤ 2*b/(a-2) := (Nat.le_div_iff_mul_le (by omega : 0<a-2)).mpr ht
  unfold demand
  refine List.mem_flatMap.mpr ⟨b-a,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.add_sub_of_le hb]
  apply List.mem_map.mpr
  exact ⟨h-2,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hh]⟩

theorem Complete.grid (g : Complete a) (ha : 13≤a) (hb : a≤b) (hb' : b≤64)
    (hh : 2≤h) (ht : (h+1)*(a-2)≤2*b)
    (hc : c≤height a b h) : GridSpan a b c (owner a b h) := by
  obtain ⟨l,ok,ids⟩ := g
  have hm := hit ha hb hb' hh ht
  rw [←ids] at hm
  obtain ⟨x,hx,hkey⟩ := List.mem_map.mp hm
  change (x.b,x.h)=(b,h) at hkey
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hkey
  unfold passed at ok
  have hv : Valid a x := of_decide_eq_true (List.all_eq_true.mp ok x hx)
  obtain ⟨H,hw,hp⟩ := hv
  exact grid_of_complex (span_project_last hc (complex_of_grid (covered H hw hp)))

#print axioms hit
#print axioms Complete.grid
end RectangularH3.Middle38.LayerScope
