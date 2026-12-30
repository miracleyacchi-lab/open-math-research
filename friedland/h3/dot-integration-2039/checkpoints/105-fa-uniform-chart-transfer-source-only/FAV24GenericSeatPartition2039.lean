import FAV24PacketRecipes2039

namespace RectangularH3.FA2039S
open RectangularH3
variable {m k d n : ℕ} {G : Type*}

/-- All rows at one actual owner/seat are partitioned into their original
physical packet mark sets. An active (reserved) packet has one eval label
by its seat embedding; an inactive packet contributes only ordinary
filler labels. Code injectivity and physical group disjointness are finite
combinatorial, and all recipe rank inputs follow uniformly. -/
theorem seat_partition_compatible2039
    (rows : Fin n→SlotRecipe2039 m k d) (group : Fin n→G) (A : G→Set (Fin m))
    (within : ∀i,RecipeWithin2039 (A (group i)) (rows i))
    (disjoint : ∀{g h},g≠h→Disjoint (A g) (A h))
    (groups : ∀g,
      (∃ u : Fin m,∃ e : Fin k⊕Fin d≃Fin m,
        ∃ kind : Fin d→Bool,∃ mask : Fin m→Bool,
        ∃ code : {i:Fin n//group i=g}→Unit⊕Fin d,
        (∀j,u≠e (.inr j)) ∧ mask u=false ∧
        (∀j,kind j=true→mask (e (.inr j))=true) ∧
        Function.Injective code ∧
        (∀i,rows i.val=evalRecipe2039 u e kind mask (code i))) ∨
      (∃ mark : {i:Fin n//group i=g}→Fin m,
        Function.Injective mark ∧ ∀i,rows i.val=.single (mark i))) :
    Function.Injective (fun i=>(rows i).pivot) ∧
      ∀i j,(rows i).compatible (rows j).pivot := by
  classical
  apply cross_packet_seat2039 rows group A within disjoint
  · intro i j heq hp
    rcases groups (group i) with
      ⟨u,e,kind,mask,code,ne,_,_,inj,hr⟩ | ⟨mark,inj,hr⟩
      -- Fix the actual shared group before forming both dependent codes.
      let y : {z:Fin n//group z=group i} := ⟨j,heq.symm⟩
      have hx : rows i=evalRecipe2039 u e kind mask (code ⟨i,rfl⟩) := hr ⟨i,rfl⟩
      have hy : rows j=evalRecipe2039 u e kind mask (code y) := hr y
      rw [hx,hy] at hp
      exact congrArg Subtype.val (inj ((evalRecipe_inj2039 u e kind mask ne) hp))
    · have hx : rows i=.single (mark ⟨i,rfl⟩) := hr ⟨i,rfl⟩
      have hy : rows j=.single (mark ⟨j,heq.symm⟩) := hr ⟨j,heq.symm⟩
      rw [hx,hy] at hp
      change mark ⟨i,rfl⟩=mark ⟨j,heq.symm⟩ at hp
      exact congrArg Subtype.val (inj hp)
  · intro i j heq
    rcases groups (group i) with
      ⟨u,e,kind,mask,code,_,hu,hsel,_,hr⟩ | ⟨mark,_,hr⟩
    · have hx : rows i=evalRecipe2039 u e kind mask (code ⟨i,rfl⟩) := hr ⟨i,rfl⟩
      have hy : rows j=evalRecipe2039 u e kind mask (code ⟨j,heq.symm⟩) := hr ⟨j,heq.symm⟩
      rw [hx,hy]
      exact evalRecipe_compatible2039 u e kind mask hu hsel _ _
    · rw [hr ⟨i,rfl⟩]
      trivial

#print axioms seat_partition_compatible2039
end RectangularH3.FA2039S
