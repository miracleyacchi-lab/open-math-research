import DirectedGraph27
import SkolemRows25

/-! A half-idempotent Skolem row on 2n colours gives ordered triangles on
6n vertices excluding only n copies of a triangle with three pendants.
Each omitted gadget admits four actual rectangular exterior products. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Six
open Skolem (Layer nx pv layers Low mate row solve row_diag row_comm row_solve)
open Finset

abbrev Color (n : ℕ) := Skolem.Color n
abbrev Point (n : ℕ) := Color n × Layer
abbrev Pair (n : ℕ) := ↑((univ : Finset (Color n)).offDiag)
abbrev FaceLabels (n : ℕ) := Pair n × Layer

variable {n : ℕ}
def low (x : Fin n) : Color n := ⟨x.val,by have := x.isLt; omega⟩
def high (x : Fin n) : Color n := mate (low x)

@[simp] theorem low_low (x : Fin n) : Low (low x) := x.isLt
@[simp] theorem high_high (x : Fin n) : ¬ Low (high x) := by simp [high]
@[simp] theorem mate_high (x : Fin n) : mate (high x)=low x := Skolem.mate_mate _
theorem low_ne_high (x y : Fin n) : low x≠high y :=
  fun h => high_high y (h ▸ low_low x)

def loc (i : Fin 6) : Layer := ⟨i.val%3,by omega⟩
def patch (x : Fin n) (i : Fin 6) : Point n :=
  if i.val<3 then (low x,loc i) else (high x,pv (loc i))

def iLow (i : Layer) : Fin 6 := ⟨i.val,by have := i.isLt; omega⟩
def iHigh (i : Layer) : Fin 6 := ⟨i.val+3,by have := i.isLt; omega⟩
@[simp] theorem patch_low (x : Fin n) (i : Layer) : patch x (iLow i)=(low x,i) := by
  have h : (iLow i).val<3 := i.isLt
  simp only [patch,h,if_pos]
  congr 1
  apply Fin.ext
  change i.val%3=i.val
  omega
@[simp] theorem patch_high (x : Fin n) (i : Layer) : patch x (iHigh i)=(high x,pv i) := by
  have h : ¬ (iHigh i).val<3 := by change ¬ i.val+3<3; omega
  have he : loc (iHigh i)=i := Fin.ext (show (i.val+3)%3=i.val by omega)
  rw [patch,if_neg h,he]

theorem patch_inj (x : Fin n) : Function.Injective (patch x) := by
  intro i j h
  apply Fin.ext
  unfold patch at h
  split at h <;> split at h
  · have hj := congrArg (fun p : Point n => p.2.val) h
    change i.val%3=j.val%3 at hj
    omega
  · exact False.elim (low_ne_high x x (congrArg Prod.fst h))
  · exact False.elim (low_ne_high x x (congrArg Prod.fst h).symm)
  · have hj := congrArg (fun p : Point n => nx p.2) h
    simp only [Skolem.nx_pv] at hj
    have hm := congrArg Fin.val hj
    change i.val%3=j.val%3 at hm
    omega

def pair {x y : Color n} (h : x≠y) : Pair n :=
  ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩⟩

def face (x y : Color n) (i : Layer) : Face (Point n) :=
  if x<y then ((x,i),(y,i),(row x y,nx i))
  else ((row x y,nx i),(x,i),(y,i))

def faces : FaceLabels n → Face (Point n) := fun (l,i) => face l.val.1 l.val.2 i

theorem faces_good (l : FaceLabels n) : Good (faces l) := by
  rcases l with ⟨⟨⟨x,y⟩,h⟩,i⟩
  have he : x≠y := (mem_offDiag.mp h).2.2
  change Good (face x y i)
  unfold face
  split <;> simp [Good,he]

theorem same (x y : Color n) (i : Layer) (h : x≠y) : ∃ l, Arc (faces l) (x,i) (y,i) := by
  refine ⟨(pair h,i),?_⟩
  change Arc (face x y i) _ _
  unfold face
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inr ⟨rfl,rfl⟩)

theorem cross [NeZero n] (x y : Color n) (i : Layer) (h : y≠row x x) :
    (∃ l, Arc (faces l) (x,i) (y,nx i)) ∧ (∃ l, Arc (faces l) (y,nx i) (x,i)) := by
  let z := solve x y
  have hr : row x z=y := row_solve x y
  have hr' : row z x=y := (row_comm _ _).trans hr
  have hx : x≠z := by intro e; rw [←e] at hr; exact h hr.symm
  rcases lt_or_gt_of_ne hx with hlt|hlt
  · refine ⟨⟨(pair hx,i),?_⟩,⟨(pair hx.symm,i),?_⟩⟩
    · change Arc (face x z i) _ _
      rw [face,if_pos hlt,hr]
      exact .inr (.inl ⟨rfl,rfl⟩)
    · change Arc (face z x i) _ _
      rw [face,if_neg (not_lt.mpr hlt.le),hr']
      exact .inr (.inl ⟨rfl,rfl⟩)
  · refine ⟨⟨(pair hx.symm,i),?_⟩,⟨(pair hx,i),?_⟩⟩
    · change Arc (face z x i) _ _
      rw [face,if_pos hlt,hr']
      exact .inr (.inr ⟨rfl,rfl⟩)
    · change Arc (face x z i) _ _
      rw [face,if_neg (not_lt.mpr hlt.le),hr]
      exact .inl ⟨rfl,rfl⟩

def Hole (i j : Fin 6) : Prop :=
  (i.val<3 ∧ j.val<3 ∧ i≠j) ∨ i.val+3=j.val ∨ j.val+3=i.val
instance (i j : Fin 6) : Decidable (Hole i j) := by unfold Hole; infer_instance

theorem hole_symm {i j : Fin 6} (h : Hole i j) : Hole j i := by
  rcases h with ⟨h₁,h₂,h₃⟩|h|h
  · exact .inl ⟨h₂,h₁,Ne.symm h₃⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem classify_cross [NeZero n] (x y : Color n) (i : Layer) :
    ((∃ l, Arc (faces l) (x,i) (y,nx i)) ∧ (∃ l, Arc (faces l) (y,nx i) (x,i))) ∨
    ∃ (k : Fin n) (u v : Fin 6), (x,i)=patch k u ∧ (y,nx i)=patch k v ∧ Hole u v := by
  by_cases h : y≠row x x
  · exact .inl (cross x y i h)
  · have h' : y=row x x := by simpa using h
    rw [row_diag] at h'
    by_cases lo : Low x
    · rw [if_pos lo] at h'
      subst y
      let k : Fin n := ⟨x.val,lo⟩
      have hx : low k=x := Fin.ext rfl
      refine .inr ⟨k,iLow i,iLow (nx i),?_,?_,?_⟩
      · rw [patch_low,hx]
      · rw [patch_low,hx]
      · exact .inl ⟨i.isLt,(nx i).isLt,fun e => Skolem.ne_nx i (Fin.ext (congrArg (fun z : Fin 6 => z.val) e))⟩
    · rw [if_neg lo] at h'
      subst y
      let k : Fin n := ⟨(mate x).val,(Skolem.low_mate x).mpr lo⟩
      have hx : low k=mate x := Fin.ext rfl
      have hh : high k=x := by rw [high,hx,Skolem.mate_mate]
      refine .inr ⟨k,iHigh (nx i),iLow (nx i),?_,?_,.inr (.inr rfl)⟩
      · rw [patch_high,Skolem.pv_nx,hh]
      · rw [patch_low,hx]

theorem classify [NeZero n] (u v : Point n) (hne : u≠v) :
    (∃ l, Arc (faces l) u v) ∨
    ∃ (k : Fin n) (i j : Fin 6), u=patch k i ∧ v=patch k j ∧ Hole i j := by
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  rcases layers i j with rfl|rfl|rfl
  · exact .inl (same x y j (fun e => hne (congrArg (fun x => (x,j)) e)))
  · rcases classify_cross x y i with h|h
    · exact .inl h.1
    · exact .inr h
  · rcases classify_cross y x (pv i) with h|⟨k,u,v,e₁,e₂,e₃⟩
    · exact .inl (by simpa only [Skolem.nx_pv] using h.2)
    · exact .inr ⟨k,v,u,by simpa only [Skolem.nx_pv] using e₂,e₁,hole_symm e₃⟩

theorem card_points (n : ℕ) : Fintype.card (Point n)=3*(2*n) := by
  simp [Point,Color,Skolem.Color,Layer,Nat.mul_comm]

theorem card_faceLabels (n : ℕ) : Fintype.card (FaceLabels n)=3*((2*n)*(2*n-1)) := by
  simp only [FaceLabels,Pair,Fintype.card_prod,Fintype.card_coe,offDiag_card,card_univ,
    Color,Skolem.Color,Layer,Fintype.card_fin]
  have h : 2*n*(2*n-1)=2*n*(2*n)-2*n := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [Nat.mul_comm _ 3,h]

theorem total_budget {n : ℕ} (hn : 0<n) :
    3*(Fintype.card (FaceLabels n)+4*n)=(3*(2*n))*(3*(2*n)-1) := by
  have h₂ : 3*(2*n)-1=3*(2*n-1)+2 := by omega
  rw [card_faceLabels,h₂]
  ring

#print axioms classify
#print axioms patch_inj
#print axioms total_budget
end RectangularH3.ShortPencil.Steiner.Directed.Six
