import FAV24PacketIndices2039

open RectangularH3
namespace RectangularH3.FA2039S

/-- The real rows contributed at a single evaluation mark: every sent
arm has its unique chosen kernel coordinate. Main and earlier tail arms
reduce to singleton coefficient rows, terminal combination arms retain the
whole actual main coefficient vector. -/
def evalRecipe2039 {m k d : ℕ} (u : Fin m) (e : Fin k⊕Fin d≃Fin m)
    (kind : Fin d→Bool) (mask : Fin m→Bool) : Unit⊕Fin d→SlotRecipe2039 m k d
| .inl _ => .single u
| .inr j => if kind j then .kernel e j mask else .single (e (.inr j))

theorem evalRecipe_pivot2039 {m k d : ℕ} (u : Fin m) (e : Fin k⊕Fin d≃Fin m)
    (kind : Fin d→Bool) (mask : Fin m→Bool) :
    (fun t=>(evalRecipe2039 u e kind mask t).pivot)=Sum.elim (fun _ : Unit=>u) (fun j=>e (.inr j)) := by
  funext t
  rcases t with t|j
  · rfl
  · simp [evalRecipe2039]
    split <;> rfl

theorem evalRecipe_inj2039 {m k d : ℕ} (u : Fin m) (e : Fin k⊕Fin d≃Fin m)
    (kind : Fin d→Bool) (mask : Fin m→Bool) (diff : ∀j,u≠e (.inr j)) :
    Function.Injective (fun t=>(evalRecipe2039 u e kind mask t).pivot) := by
  rw [evalRecipe_pivot2039]
  intro x y h
  rcases x with x|x <;> rcases y with y|y
  · congr
  · exact False.elim (diff y h)
  · exact False.elim (diff x h.symm)
  · exact congrArg Sum.inr (Sum.inr_injective (e.injective h))

theorem evalRecipe_compatible2039 {m k d : ℕ} (u : Fin m) (e : Fin k⊕Fin d≃Fin m)
    (kind : Fin d→Bool) (mask : Fin m→Bool) (hu : mask u=false)
    (sel : ∀j,kind j=true→mask (e (.inr j))=true) :
    ∀x y,(evalRecipe2039 u e kind mask x).compatible
      (evalRecipe2039 u e kind mask y).pivot := by
  intro x y
  have hp := congrFun (evalRecipe_pivot2039 u e kind mask) y
  rw [hp]
  rcases x with x|x
  · trivial
  simp only [evalRecipe2039]
  by_cases h : kind x=true
  · rw [if_pos h]
    refine ⟨sel x h,?_⟩
    rcases y with y|y
    · simp [hu]
    · intro _
      exact ⟨y,rfl⟩
  · rw [if_neg h]
    trivial

/-- A packet recipe's pivot and coefficient support belong to one
physical packet. For a different packet or unreserved filler position,
the compatibility condition follows from that actual support exclusion. -/
def RecipeWithin2039 {m k d : ℕ} (A : Set (Fin m)) (x : SlotRecipe2039 m k d) : Prop :=
  x.pivot∈A ∧ match x with
  | .single _ => True
  | .kernel e j mask => mask (e (.inr j))=true ∧ ∀ t,mask t=true→t∈A

theorem recipe_compatible_outside2039 {m k d : ℕ} (A : Set (Fin m))
    (x : SlotRecipe2039 m k d) (h : RecipeWithin2039 A x) (t : Fin m) (out : t∉A) :
    x.compatible t := by
  cases x with
  | single j => trivial
  | kernel e j mask =>
    exact ⟨h.2.1,fun ht=>False.elim (out (h.2.2 t ht))⟩

/-- All source rows in a seat: compatible within each packet and
disjoint physical marks across packets/fillers yield the exact rank
premises for ownerActiveRecipes, without assuming independence. -/
theorem cross_packet_seat2039 {m k d n : ℕ} {G : Type*}
    (rows : Fin n→SlotRecipe2039 m k d) (group : Fin n→G) (A : G→Set (Fin m))
    (within : ∀i,RecipeWithin2039 (A (group i)) (rows i))
    (disj : ∀{g h},g≠h→Disjoint (A g) (A h))
    (injSame : ∀i j,group i=group j→(rows i).pivot=(rows j).pivot→i=j)
    (okSame : ∀i j,group i=group j→(rows i).compatible (rows j).pivot) :
    Function.Injective (fun i=>(rows i).pivot) ∧
      ∀i j,(rows i).compatible (rows j).pivot := by
  classical
  have outside (i j : Fin n) (h : group i≠group j) : (rows j).pivot∉A (group i) :=
    fun hi=>(Set.disjoint_left.mp (disj h)) hi (within j).1
  constructor
  · intro i j h
    by_cases same : group i=group j
    · exact injSame i j same h
    · change (rows i).pivot=(rows j).pivot at h
      exact False.elim (outside i j same (by rw [←h]; exact (within i).1))
  · intro i j
    by_cases same : group i=group j
    · exact okSame i j same
    · exact recipe_compatible_outside2039 _ _ (within i) _ (outside i j same)

#print axioms evalRecipe_inj2039
#print axioms evalRecipe_compatible2039
#print axioms recipe_compatible_outside2039
#print axioms cross_packet_seat2039
end RectangularH3.FA2039S
