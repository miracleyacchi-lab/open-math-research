import FAV24PacketRecipes2039
import FAV24PhysicalArmCounts2039

namespace RectangularH3.FA2039S
open RectangularH3

/-- Abstract *actual owner coordinates*, partitioned into the
variable-length packet groups of V24. This is only finite arithmetic:
the packet partition is an equivalence of original owner label indices,
and each packet retains its true main and tail lengths. -/
structure OwnerPacketPartition2039 (m d : ℕ) (G : Type*) where
  k : G→ℕ
  q : G→ℕ
  fit : ∀g,d+1≤k g
  tailFit : ∀g,q g≤d
  coords : (Σg:G,Fin (k g+q g))≃Fin m

namespace OwnerPacketPartition2039
variable {m d : ℕ} {G : Type*} (D : OwnerPacketPartition2039 m d G)

def mark (g : G) (u : Fin (D.k g+D.q g)) : Fin m := D.coords ⟨g,u⟩
theorem mark_inj (g : G) : Function.Injective (D.mark g) := by
  intro i j eq
  exact eq_of_heq (Sigma.mk.inj_iff.mp (D.coords.injective eq)).2

def packetSet (g : G) : Set (Fin m) := Set.range (D.mark g)
theorem packetDisjoint {g h : G} (ne : g≠h) : Disjoint (D.packetSet g) (D.packetSet h) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  exact ne (Sigma.mk.inj_iff.mp (D.coords.injective (hx.trans hy.symm))).1

/-- The actual local chosen coordinate map for every eval, with neither
fixed-length restriction nor individual grid/rank computation. -/
def localPick (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) : Fin (D.k g+D.q g) :=
  if h:u.val<D.k g then mainPick2039 (q:=D.q g) (D.fit g) ⟨u.val,h⟩ w
  else tailPick2039 (D.fit g) (D.tailFit g) ⟨u.val-D.k g,by have hu:=u.isLt;omega⟩ w

theorem localPick_inj (g : G) (u : Fin (D.k g+D.q g)) :
    Function.Injective (D.localPick g u) := by
  unfold localPick
  split
  · exact mainPick_injective2039 _ _
  · exact tailPick_injective2039 _ _ _

theorem localPick_ne (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) :
    D.localPick g u w≠u := by
  unfold localPick
  split
  · intro eq
    exact mainPick_not_eval2039 (D.fit g) ⟨u.val,by assumption⟩ w
      (eq.trans (Fin.ext rfl))
  · rename_i hu
    intro eq
    exact tailPick_not_eval2039 (D.fit g) (D.tailFit g)
      ⟨u.val-D.k g,by have :=u.isLt;omega⟩ w
      (eq.trans (Fin.ext (by change u.val=D.k g+(u.val-D.k g);omega)))

def chosen (g : G) (u : Fin (D.k g+D.q g)) : Fin d↪Fin m :=
  ⟨fun w=>D.mark g (D.localPick g u w),(D.mark_inj g).comp (D.localPick_inj g u)⟩

theorem chosen_ne (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) :
    D.mark g u≠D.chosen g u w :=
  fun h=>D.localPick_ne g u w ((D.mark_inj g) h).symm

theorem chosenWithin (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) :
    D.chosen g u w∈D.packetSet g := ⟨D.localPick g u w,rfl⟩

noncomputable section
/-- Choose an actual complement to the true selected owner coordinates.
The proof is the previously accepted finite complement theorem, not a
per-plan permutation or rank witness. -/
def selectedEquiv {k : ℕ} (count : k+d=m) (g : G) (u : Fin (D.k g+D.q g)) :
    Fin k⊕Fin d≃Fin m := Classical.choose (extend_selection2039 count (D.chosen g u))

theorem selectedEquiv_inr {k : ℕ} (count : k+d=m) (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) :
    D.selectedEquiv count g u (.inr w)=D.chosen g u w :=
  Classical.choose_spec (extend_selection2039 count (D.chosen g u)) w

theorem selectedEquiv_disjoint {k : ℕ} (count : k+d=m) (g : G) (u : Fin (D.k g+D.q g))
    (x : Fin k) (w : Fin d) :
    D.selectedEquiv count g u (.inl x)≠D.chosen g u w := by
  rw [←D.selectedEquiv_inr count g u w]
  intro eq
  have h : (Sum.inl x : Fin k⊕Fin d)=Sum.inr w := (D.selectedEquiv count g u).injective eq
  cases h

/-- The original terminal combination kind and true main-coordinate mask.
For a main eval, no kernel row is active and the (irrelevant) mask is
chosen zero. For a tail eval the mask is exactly all true main coordinates
in that same physical packet, never an unrelated owner point. -/
def kind (g : G) (u : Fin (D.k g+D.q g)) (w : Fin d) : Bool :=
  decide (D.k g≤u.val ∧ u.val-D.k g≤w.val)
def mask (g : G) (u : Fin (D.k g+D.q g)) (x : Fin m) : Bool :=
  if D.k g≤u.val then
    decide (∃j:Fin (D.k g),D.mark g (Fin.castLEEmb (show D.k g≤D.k g+D.q g by omega) j)=x)
  else false

theorem evalMaskFalse (g : G) (u : Fin (D.k g+D.q g)) : D.mask g u (D.mark g u)=false := by
  classical
  unfold mask
  split
  · apply decide_eq_false
    rintro ⟨j,hj⟩
    have h' := congrArg Fin.val ((D.mark_inj g) hj)
    change j.val=u.val at h'
    have hj' := j.isLt
    omega
  · rfl

theorem selectedMaskTrue {k : ℕ} (count : k+d=m) (g : G) (u : Fin (D.k g+D.q g))
    (w : Fin d) (kind : D.kind g u w=true) :
    D.mask g u (D.selectedEquiv count g u (.inr w))=true := by
  classical
  have h : D.k g≤u.val ∧ u.val-D.k g≤w.val := of_decide_eq_true kind
  rw [D.selectedEquiv_inr count g u w]
  unfold mask
  rw [if_pos h.1]
  apply decide_eq_true
  have hu : ¬u.val<D.k g := not_lt.mpr h.1
  let j : Fin (D.k g) := ⟨w.val-(u.val-D.k g),by have hw:=w.isLt;have hf:=D.fit g;omega⟩
  refine ⟨j,?_⟩
  change D.mark g (Fin.castLEEmb _ j)=D.mark g (D.localPick g u w)
  apply congrArg (D.mark g)
  apply Fin.ext
  change j.val=(D.localPick g u w).val
  rw [localPick,dif_neg hu]
  rw [tailPick_main2039 _ _ _ _ h.2]
  rfl

theorem maskWithin (g : G) (u : Fin (D.k g+D.q g)) (x : Fin m)
    (h : D.mask g u x=true) : x∈D.packetSet g := by
  classical
  unfold mask at h
  split at h
  · obtain ⟨j,hj⟩ := of_decide_eq_true h
    exact ⟨Fin.castLEEmb (show D.k g≤D.k g+D.q g by omega) j,hj⟩
  · contradiction

/-- Exact full eval recipe within its own original physical group. -/
theorem evalRecipeWithin {k : ℕ} (count : k+d=m) (g : G)
    (u : Fin (D.k g+D.q g)) (z : Unit⊕Fin d) :
    RecipeWithin2039 (D.packetSet g)
      (evalRecipe2039 (D.mark g u) (D.selectedEquiv count g u)
        (D.kind g u) (D.mask g u) z) := by
  cases z with
  | inl _ =>
    exact ⟨⟨u,rfl⟩,trivial⟩
  | inr w =>
    change RecipeWithin2039 (D.packetSet g)
      (if D.kind g u w=true then .kernel (D.selectedEquiv count g u) w (D.mask g u)
        else .single (D.selectedEquiv count g u (.inr w)))
    by_cases h:D.kind g u w=true
    · rw [if_pos h]
      refine ⟨?_,D.selectedMaskTrue count g u w h,?_⟩
      · change D.selectedEquiv count g u (.inr w)∈D.packetSet g
        rw [D.selectedEquiv_inr]
        exact D.chosenWithin g u w
      · exact fun x hx=>D.maskWithin g u x hx
    · rw [if_neg h]
      refine ⟨?_,trivial⟩
      change D.selectedEquiv count g u (.inr w)∈D.packetSet g
      rw [D.selectedEquiv_inr]
      exact D.chosenWithin g u w

theorem evalRecipePrivatePivots {k : ℕ} (count : k+d=m) (g : G)
    (u : Fin (D.k g+D.q g)) :
    Function.Injective (fun z=>(evalRecipe2039 (D.mark g u)
      (D.selectedEquiv count g u) (D.kind g u) (D.mask g u) z).pivot) := by
  apply evalRecipe_inj2039
  intro w
  rw [D.selectedEquiv_inr]
  exact D.chosen_ne g u w

theorem evalRecipeTrueCompatibility {k : ℕ} (count : k+d=m) (g : G)
    (u : Fin (D.k g+D.q g)) :
    ∀x y,(evalRecipe2039 (D.mark g u) (D.selectedEquiv count g u)
      (D.kind g u) (D.mask g u) x).compatible
      (evalRecipe2039 (D.mark g u) (D.selectedEquiv count g u)
        (D.kind g u) (D.mask g u) y).pivot := by
  apply evalRecipe_compatible2039
  · exact D.evalMaskFalse g u
  · exact D.selectedMaskTrue count g u

end
end OwnerPacketPartition2039
#print axioms OwnerPacketPartition2039.selectedEquiv_inr
#print axioms OwnerPacketPartition2039.evalRecipeWithin
#print axioms OwnerPacketPartition2039.evalRecipePrivatePivots
#print axioms OwnerPacketPartition2039.evalRecipeTrueCompatibility
end RectangularH3.FA2039S
