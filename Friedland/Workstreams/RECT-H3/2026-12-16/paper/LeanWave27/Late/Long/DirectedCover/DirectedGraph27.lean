import BoseLaw25
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

namespace RectangularH3.ShortPencil.Steiner.Directed
open Skolem (Layer nx pv layers)
open Bose (Color row solve row_comm row_solve row_diag)
open Finset

abbrev Face (X : Type) := X × X × X

def Good {X : Type} (t : Face X) : Prop :=
  t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2
def Arc {X : Type} (t : Face X) (u v : X) : Prop :=
  (u=t.1 ∧ v=t.2.1) ∨ (u=t.1 ∧ v=t.2.2) ∨ (u=t.2.1 ∧ v=t.2.2)

instance {X : Type} [DecidableEq X] (t : Face X) : Decidable (Good t) := by
  unfold Good; infer_instance
instance {X : Type} [DecidableEq X] (t : Face X) (u v : X) : Decidable (Arc t u v) := by
  unfold Arc; infer_instance

def transport {X Y : Type} (f : X → Y) (t : Face X) : Face Y :=
  (f t.1,f t.2.1,f t.2.2)

theorem good_map {X Y : Type} {f : X → Y} (hf : Function.Injective f) {t : Face X}
    (h : Good t) : Good (transport f t) :=
  ⟨hf.ne h.1,hf.ne h.2.1,hf.ne h.2.2⟩

theorem arc_map {X Y : Type} (f : X → Y) {t : Face X} {u v : X}
    (h : Arc t u v) : Arc (transport f t) (f u) (f v) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

/-- Transitive directed triples partitioning both directions of K4.
The fourth point replaces a vertical line in each colour. -/
def vert : Fin 4 → Face (Option Layer)
  | 0 => (some 0,some 1,some 2)
  | 1 => (some 1,some 0,none)
  | 2 => (some 2,none,some 0)
  | _ => (none,some 2,some 1)

theorem vert_good : ∀ k, Good (vert k) := by decide +kernel
theorem vert_cover : ∀ u v, u≠v → ∃ k, Arc (vert k) u v := by decide +kernel

abbrev Point (n : ℕ) := Option (Color n × Layer)
abbrev Ordered (n : ℕ) := ↑((univ : Finset (Color n)).offDiag)
abbrev Lines (n : ℕ) := (Color n × Fin 4) ⊕ (Ordered n × Layer)
variable {n : ℕ}
def pt (x : Color n) (i : Layer) : Point n := some (x,i)
def atColor (x : Color n) : Option Layer → Point n
  | none => none
  | some i => pt x i

theorem atColor_injective (x : Color n) : Function.Injective (atColor x) := by
  rintro (_|i) (_|j) <;> simp [atColor,pt]

def pair {x y : Color n} (h : x≠y) : Ordered n :=
  ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩⟩

def cross (x y : Color n) (i : Layer) : Face (Point n) :=
  if x<y then (pt x i,pt y i,pt (row x y) (nx i))
  else (pt (row x y) (nx i),pt x i,pt y i)

def lines (n : ℕ) : Lines n → Face (Point n)
  | .inl (x,k) => transport (atColor x) (vert k)
  | .inr (e,i) => cross e.val.1 e.val.2 i

theorem lines_good (e : Lines n) : Good (lines n e) := by
  rcases e with ⟨x,k⟩|⟨⟨⟨x,y⟩,h⟩,i⟩
  · exact good_map (atColor_injective x) (vert_good k)
  have ne : x≠y := (mem_offDiag.mp h).2.2
  change Good (cross x y i)
  unfold cross
  split <;> simp [Good,pt,ne]

theorem same_color (x : Color n) {u v : Option Layer} (h : u≠v) :
    ∃ e, Arc (lines n e) (atColor x u) (atColor x v) := by
  obtain ⟨k,hk⟩ := vert_cover u v h
  exact ⟨.inl (x,k),arc_map _ hk⟩

theorem up_down (x y : Color n) (i : Layer) (h : x≠y) :
    (∃ e, Arc (lines n e) (pt x i) (pt y (nx i))) ∧
    (∃ e, Arc (lines n e) (pt y (nx i)) (pt x i)) := by
  let z := solve x y
  have hr : row x z=y := row_solve x y
  have hr' : row z x=y := (row_comm _ _).trans hr
  have hx : x≠z := by intro he; rw [←he,row_diag] at hr; exact h hr
  rcases lt_or_gt_of_ne hx with hlt|hlt
  · refine ⟨⟨.inr (pair hx,i),?_⟩,⟨.inr (pair hx.symm,i),?_⟩⟩
    · change Arc (cross x z i) _ _
      rw [cross,if_pos hlt,hr]
      exact .inr (.inl ⟨rfl,rfl⟩)
    · change Arc (cross z x i) _ _
      rw [cross,if_neg (not_lt.mpr hlt.le),hr']
      exact .inr (.inl ⟨rfl,rfl⟩)
  · refine ⟨⟨.inr (pair hx.symm,i),?_⟩,⟨.inr (pair hx,i),?_⟩⟩
    · change Arc (cross z x i) _ _
      rw [cross,if_pos hlt,hr']
      exact .inr (.inr ⟨rfl,rfl⟩)
    · change Arc (cross x z i) _ _
      rw [cross,if_neg (not_lt.mpr hlt.le),hr]
      exact .inl ⟨rfl,rfl⟩

theorem lines_cover (u v : Point n) (h : u≠v) :
    ∃ e, Arc (lines n e) u v := by
  rcases u with _|⟨x,i⟩ <;> rcases v with _|⟨y,j⟩
  · exact False.elim (h rfl)
  · exact same_color y (u:=none) (v:=some j) (by simp)
  · exact same_color x (u:=some i) (v:=none) (by simp)
  change ∃ e, Arc (lines n e) (pt x i) (pt y j)
  by_cases he : x=y
  · subst y
    exact same_color x (u:=some i) (v:=some j) (fun hh => h (congrArg (atColor x) hh))
  rcases layers i j with rfl|rfl|rfl
  · refine ⟨.inr (pair he,j),?_⟩
    change Arc (cross x y j) _ _
    unfold cross
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact (up_down x y i he).1
  · simpa only [Skolem.nx_pv] using (up_down y x (pv i) (Ne.symm he)).2

def size (n : ℕ) := 3*(2*n+1)+1
def slots (n : ℕ) := (3*n+2)*(2*n+1)

theorem card_points (n : ℕ) : Fintype.card (Point n)=size n := by
  simp [Point,Color,Layer,size,Nat.mul_comm]

theorem card_lines (n : ℕ) : Fintype.card (Lines n)=2*slots n := by
  simp only [Lines,Ordered,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
    offDiag_card,card_univ,Color,Layer,Fintype.card_fin,slots]
  rw [show (2*n+1)*(2*n+1)-(2*n+1)=(2*n+1)*(2*n) by
    rw [Nat.mul_add (2*n+1) (2*n) 1,Nat.mul_one,Nat.add_sub_cancel]]
  ring

theorem budget (n : ℕ) : 3*(2*slots n)=size n*(size n-1) := by
  unfold size slots
  rw [Nat.add_sub_cancel]
  ring

#print axioms lines_cover
#print axioms lines_good
#print axioms card_lines
end RectangularH3.ShortPencil.Steiner.Directed
