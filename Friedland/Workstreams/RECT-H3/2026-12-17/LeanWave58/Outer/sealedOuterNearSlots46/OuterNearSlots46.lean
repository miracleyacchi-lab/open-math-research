import OuterNearCore45

/-! LINEAR_NEAR: splice the per-edge literal reservations and a Hall
matching of residual labels. The Hall matching is an explicitly
typed input; no geometric rank theorem is assumed or obtained here. -/
namespace RectangularH3.PaperOuter44.Labels

structure SlotIso (A B : Type) where
  fwd : A → B
  inv : B → A
  left : ∀ v, inv (fwd v) = v
  right : ∀ v, fwd (inv v) = v

namespace SlotIso
variable {A B C U V : Type}

def refl (A : Type) : SlotIso A A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def symm (f : SlotIso A B) : SlotIso B A := ⟨f.inv,f.fwd,f.right,f.left⟩

def comp (f : SlotIso A B) (g : SlotIso B C) : SlotIso A C where
  fwd v := g.fwd (f.fwd v)
  inv v := f.inv (g.inv v)
  left v := (congrArg f.inv (g.left (f.fwd v))).trans (f.left v)
  right v := (congrArg g.fwd (f.right (g.inv v))).trans (g.right v)

def prodLeft (f : SlotIso A B) (U : Type) : SlotIso (A × U) (B × U) where
  fwd | (x,v) => (f.fwd x,v)
  inv | (y,v) => (f.inv y,v)
  left | (x,v) => congrArg (fun z => (z,v)) (f.left x)
  right | (y,v) => congrArg (fun z => (z,v)) (f.right y)

def sumLeft (f : SlotIso A B) (U : Type) : SlotIso (Sum A U) (Sum B U) where
  fwd | .inl x => .inl (f.fwd x) | .inr v => .inr v
  inv | .inl y => .inl (f.inv y) | .inr v => .inr v
  left | .inl x => congrArg Sum.inl (f.left x) | .inr _ => rfl
  right | .inl y => congrArg Sum.inl (f.right y) | .inr _ => rfl

def sumCongr (f : SlotIso A B) (g : SlotIso U V) : SlotIso (Sum A U) (Sum B V) where
  fwd | .inl x => .inl (f.fwd x) | .inr x => .inr (g.fwd x)
  inv | .inl x => .inl (f.inv x) | .inr x => .inr (g.inv x)
  left | .inl x => congrArg Sum.inl (f.left x) | .inr x => congrArg Sum.inr (g.left x)
  right | .inl x => congrArg Sum.inl (f.right x) | .inr x => congrArg Sum.inr (g.right x)

def sigmaSum {I : Type} (A B : I → Type) :
    SlotIso (Σ i, Sum (A i) (B i)) (Sum (Sigma A) (Sigma B)) where
  fwd | ⟨i,.inl x⟩ => .inl ⟨i,x⟩ | ⟨i,.inr y⟩ => .inr ⟨i,y⟩
  inv | .inl ⟨i,x⟩ => ⟨i,.inl x⟩ | .inr ⟨i,y⟩ => ⟨i,.inr y⟩
  left | ⟨_,.inl _⟩ => rfl | ⟨_,.inr _⟩ => rfl
  right | .inl ⟨_,_⟩ => rfl | .inr ⟨_,_⟩ => rfl

def fibers {I : Type} {S T : I → Type} (f : ∀ i, SlotIso (S i) (T i)) :
    SlotIso (Sigma S) (Sigma T) where
  fwd | ⟨i,x⟩ => ⟨i,(f i).fwd x⟩
  inv | ⟨i,y⟩ => ⟨i,(f i).inv y⟩
  left | ⟨i,x⟩ => congrArg (Sigma.mk i) ((f i).left x)
  right | ⟨i,y⟩ => congrArg (Sigma.mk i) ((f i).right y)
end SlotIso

def castSlots {u v : Nat} (h : u = v) : SlotIso (Fin u) (Fin v) :=
  by cases h; exact SlotIso.refl (Fin u)

def splitFin (u v : Nat) : SlotIso (Fin (u+v)) (Sum (Fin u) (Fin v)) where
  fwd := Fin.addCases (motive := fun _ => Sum (Fin u) (Fin v)) Sum.inl Sum.inr
  inv | .inl x => x.castAdd v | .inr y => y.natAdd u
  left := Fin.addCases
    (fun i => by rw [Fin.addCases_left])
    (fun i => by rw [Fin.addCases_right])
  right
    | .inl i => by
      change Fin.addCases (motive := fun _ => Sum (Fin u) (Fin v)) Sum.inl Sum.inr
        (Fin.castAdd v i) = Sum.inl i
      rw [Fin.addCases_left]
    | .inr i => by
      change Fin.addCases (motive := fun _ => Sum (Fin u) (Fin v)) Sum.inl Sum.inr
        (Fin.natAdd u i) = Sum.inr i
      rw [Fin.addCases_right]

private def pack {u p : Nat} (z : Fin u × Fin p) : Fin (p*u) :=
  ⟨p*z.1.val+z.2.val, by
    calc
      _ < p*z.1.val+p := Nat.add_lt_add_left z.2.isLt _
      _ = p*(z.1.val+1) := (Nat.mul_add_one p z.1.val).symm
      _ ≤ p*u := Nat.mul_le_mul_left _ z.1.isLt⟩

private def unpack {u p : Nat} (hp : 0<p) (z : Fin (p*u)) : Fin u × Fin p :=
  (⟨z.val/p, (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [Nat.mul_comm u p]; exact z.isLt)⟩, ⟨z.val%p,Nat.mod_lt _ hp⟩)

def packFin (u p : Nat) (hp : 0<p) : SlotIso (Fin u × Fin p) (Fin (p*u)) where
  fwd := pack
  inv := unpack hp
  left := by
    intro v
    cases v with
    | mk i k =>
      have hi : (unpack hp (pack (i,k))).1 = i := Fin.ext (by
        change (p*i.val+k.val)/p = i.val
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt k.isLt, Nat.add_zero])
      have hk : (unpack hp (pack (i,k))).2 = k := Fin.ext (by
        change (p*i.val+k.val)%p = k.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt])
      calc
        _ = (i,(unpack hp (pack (i,k))).2) :=
          congrArg (fun x => (x,(unpack hp (pack (i,k))).2)) hi
        _ = (i,k) := congrArg (fun x => (i,x)) hk
  right z := Fin.ext (Nat.div_add_mod z.val p)

/-- Enumerations of the actual labels and allowed endpoints are explicit.
The reserved labels are a literal product with Fin p; residual labels
are the disjoint complement of that width. -/
def cutRaw {Label Edge : Type} {raw k p : Nat}
    (catalog : SlotIso Label (Fin raw)) (edges : SlotIso Edge (Fin k))
    (hp : 0<p) (width : p*k≤raw) :
    SlotIso Label (Sum (Edge × Fin p) (Fin (raw-p*k))) :=
  let e : raw = p*k+(raw-p*k) :=
    (Nat.sub_add_cancel width).symm.trans (Nat.add_comm _ _)
  let codes : SlotIso (Edge × Fin p) (Fin (p*k)) :=
    (edges.prodLeft (Fin p)).comp (packFin k p hp)
  catalog.comp ((castSlots e).comp ((splitFin (p*k) (raw-p*k)).comp
    (codes.symm.sumLeft (Fin (raw-p*k)))))

theorem row_affords {a m raw k : Nat}
    (ha : a≤47) (hm : 200*a≤m) (hraw : m≤raw) (hk : k≤a) :
    (a+17)*k≤raw := by
  have e := Nat.mul_le_mul_left (a+17) hk
  rw [Nat.mul_comm (a+17) a] at e
  exact Nat.le_trans e (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<3))
    (Nat.le_trans (Core.reserve ha hm) hraw))

section Splice
variable {I J : Type}
abbrev Out (allowed : I → J → Prop) (i : I) := {j : J // allowed i j}
abbrev In (allowed : I → J → Prop) (j : J) := {i : I // allowed i j}

/-- This is the sole Hall input. The integers agree with the actual
indexed residual labels; totality and compatibility are not inferred
from a bare dimension equality. -/
structure HallInput (allowed : I → J → Prop) (supply : I → Nat) (demand : J → Nat) where
  matchSlots : SlotIso (Σ i, Fin (supply i)) (Σ j, Fin (demand j))
  permits : ∀ u, allowed u.1 (matchSlots.fwd u).1

variable {allowed : I → J → Prop} {supply : I → Nat} {demand : J → Nat} {p : Nat}
abbrev Src (i : I) := Sum (Out allowed i × Fin p) (Fin (supply i))
abbrev Dst (j : J) := Sum (In allowed j × Fin p) (Fin (demand j))

def reserveSwap (p : Nat) :
    SlotIso (Σ i, Out allowed i × Fin p) (Σ j, In allowed j × Fin p) where
  fwd | ⟨i,(⟨j,ok⟩,k)⟩ => ⟨j,(⟨i,ok⟩,k)⟩
  inv | ⟨j,(⟨i,ok⟩,k)⟩ => ⟨i,(⟨j,ok⟩,k)⟩
  left | ⟨_,(⟨_,_⟩,_)⟩ => rfl
  right | ⟨_,(⟨_,_⟩,_)⟩ => rfl

def splice (h : HallInput allowed supply demand) :
    SlotIso (Σ i, @Src I J allowed supply p i) (Σ j, @Dst I J allowed demand p j) :=
  let row := SlotIso.sigmaSum (fun i => Out allowed i × Fin p) (fun i => Fin (supply i))
  let col := SlotIso.sigmaSum (fun j => In allowed j × Fin p) (fun j => Fin (demand j))
  row.comp (((reserveSwap (allowed:=allowed) p).sumCongr h.matchSlots).comp col.symm)

theorem splice_allowed (h : HallInput allowed supply demand)
    (u : Σ i, @Src I J allowed supply p i) :
    allowed u.1 ((splice (p:=p) h).fwd u).1 := by
  cases u with
  | mk i v =>
    cases v with
    | inl r =>
      cases r with
      | mk j k =>
        cases j with
        | mk j ok => exact ok
    | inr k => exact h.permits ⟨i,k⟩

variable {S : I → Type} {T : J → Type}
variable (row : ∀ i, SlotIso (S i) (@Src I J allowed supply p i))
variable (col : ∀ j, SlotIso (T j) (@Dst I J allowed demand p j))
variable (h : HallInput allowed supply demand)

def assignment : SlotIso (Sigma S) (Sigma T) :=
  (SlotIso.fibers row).comp ((splice (p:=p) h).comp (SlotIso.fibers col).symm)

theorem assignment_allowed (u : Sigma S) : allowed u.1 ((assignment row col h).fwd u).1 :=
  splice_allowed h ⟨u.1,(row u.1).fwd u.2⟩

/-- All p distinct marks on each allowed edge go from the specified
original source labels to the specified original receiver labels. -/
theorem keep_label (i : I) (j : J) (ok : allowed i j) (k : Fin p) :
    (assignment row col h).fwd ⟨i,(row i).inv (.inl (⟨j,ok⟩,k))⟩ =
      ⟨j,(col j).inv (.inl (⟨i,ok⟩,k))⟩ := by
  change (SlotIso.fibers col).inv
    ((splice (p:=p) h).fwd ⟨i,(row i).fwd ((row i).inv (.inl (⟨j,ok⟩,k)))⟩) = _
  rw [(row i).right] <;> rfl

theorem distinct_labels (i : I) (j : J) (ok : allowed i j) {k l : Fin p}
    (eq : (row i).inv (.inl (⟨j,ok⟩,k)) = (row i).inv (.inl (⟨j,ok⟩,l))) : k=l := by
  have h₀ := congrArg (row i).fwd eq
  rw [(row i).right (.inl (⟨j,ok⟩,k)), (row i).right (.inl (⟨j,ok⟩,l))] at h₀
  exact congrArg Prod.snd (Sum.inl.inj h₀)
end Splice

/-- Compose the checked row budget, exact real label catalogs, and the
explicit Hall matching on the remaining capacities. No new labels are
created on either side of the final bijection. -/
def fromRoster {I J : Type} {allowed : I → J → Prop}
    {S : I → Type} {T : J → Type} {a m : Nat}
    {rawS out : I → Nat} {rawT incoming : J → Nat}
    (ha : a≤47) (hm : 200*a≤m)
    (catalogS : ∀ i, SlotIso (S i) (Fin (rawS i)))
    (catalogT : ∀ j, SlotIso (T j) (Fin (rawT j)))
    (edgesS : ∀ i, SlotIso (Out allowed i) (Fin (out i)))
    (edgesT : ∀ j, SlotIso (In allowed j) (Fin (incoming j)))
    (sender : ∀ i, m≤rawS i) (degree : ∀ i, out i≤a)
    (seat : ∀ j, (a+17)*incoming j≤rawT j)
    (hall : HallInput allowed (fun i => rawS i-(a+17)*out i)
       (fun j => rawT j-(a+17)*incoming j)) :
    {e : SlotIso (Sigma S) (Sigma T) // ∀ u, allowed u.1 (e.fwd u).1} :=
  let hp : 0<a+17 := Nat.lt_of_lt_of_le (by decide : 0<17) (Nat.le_add_left 17 a)
  let row := fun i => cutRaw (catalogS i) (edgesS i) hp (row_affords ha hm (sender i) (degree i))
  let col := fun j => cutRaw (catalogT j) (edgesT j) hp (seat j)
  ⟨assignment row col hall, assignment_allowed row col hall⟩

#print axioms cutRaw
#print axioms row_affords
#print axioms assignment
#print axioms assignment_allowed
#print axioms keep_label
#print axioms distinct_labels
#print axioms fromRoster
end RectangularH3.PaperOuter44.Labels
